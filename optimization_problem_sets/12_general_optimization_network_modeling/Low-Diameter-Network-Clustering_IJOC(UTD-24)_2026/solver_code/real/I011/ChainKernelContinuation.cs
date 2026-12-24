// P0198: complete normalized parent -> degree-2 matching kernel -> bounded
// simple alternating paths. This computes only the singleton/edge subclass.
// The chain parity construction follows the pinned 20261106 tiny research;
// loading, compact representation, search and original-path journal are new.
using System;
using System.IO;
using System.IO.Compression;
using System.IO.MemoryMappedFiles;
using System.Collections.Generic;
using System.Diagnostics;
using System.Security.Cryptography;
using System.Text;
using System.Web.Script.Serialization;

public sealed class Pin { public string path; public string sha256; public long bytes; }
public sealed class Config {
  public string schema, kind, output_dir, input_sha256;
  public int n, m, higher, residual_n, residual_m, parent_objective, lower_bound;
  public Pin offsets, neighbors, residual, parent, engine_source, engine_binary;
  public Pin[] evidence;
  public long memory_limit_bytes, minimum_available_bytes, journal_limit_bytes, output_limit_bytes, search_neighbor_limit;
  public double construction_wall_seconds, search_cpu_seconds;
  public int max_kernel_edges, max_original_vertices, per_root_neighbors;
}
public sealed class Limits {
  public long accounted, peakAccounted, limit;
  public Stopwatch wall = Stopwatch.StartNew();
  public double constructionSeconds;
  public bool construction = true;
  public string phase = "startup";
  public void Reserve(long bytes) {
    if(bytes < 0 || accounted > limit - bytes) throw new Exception("MEMORY_ACCOUNTING_LIMIT: " + phase);
    accounted += bytes; peakAccounted = Math.Max(peakAccounted, accounted); Check();
  }
  public void Check() {
    if(construction && wall.Elapsed.TotalSeconds > constructionSeconds) throw new Exception("CONSTRUCTION_WALL_LIMIT: includes hashes, complete parent loading and kernel build");
    if(Process.GetCurrentProcess().WorkingSet64 > limit) throw new Exception("PROCESS_WORKING_SET_LIMIT");
  }
}
public sealed class Blocks<T> where T:struct {
  const int SHIFT=16, SIZE=1<<SHIFT;
  readonly List<T[]> blocks=new List<T[]>();
  readonly Limits limits; readonly int width;
  public uint Count;
  public Blocks(Limits l,int w) { limits=l; width=w; }
  public uint Add(T x) {
    if((Count & (SIZE-1))==0) { limits.Reserve((long)SIZE*width+128); blocks.Add(new T[SIZE]); }
    uint i=Count++; blocks[(int)(i>>SHIFT)][(int)(i&(SIZE-1))]=x; return i;
  }
  public T this[uint i] { get { return blocks[(int)(i>>SHIFT)][(int)(i&(SIZE-1))]; } }
}
public struct Chain { public uint A,B,First,Last,K,Dummy,Unmatched,UnmatchedPrevious; }
public struct Edge { public uint A,B,Chain; }
public unsafe sealed class ReadMap:IDisposable {
  MemoryMappedFile map; MemoryMappedViewAccessor view; byte* ptr;
  public uint* Data;
  public ReadMap(Pin p,Limits l) {
    l.Reserve(p.bytes);
    map=MemoryMappedFile.CreateFromFile(p.path,FileMode.Open,null,0,MemoryMappedFileAccess.Read);
    view=map.CreateViewAccessor(0,p.bytes,MemoryMappedFileAccess.Read);
    view.SafeMemoryMappedViewHandle.AcquirePointer(ref ptr); Data=(uint*)(ptr+view.PointerOffset);
  }
  public void Dispose() { if(view!=null) { view.SafeMemoryMappedViewHandle.ReleasePointer(); view.Dispose(); map.Dispose(); view=null; } }
}
// Prevent the framework inflater from buffering past the final gzip footer.
// At most 64 KiB is supplied one compressed byte at a time; the bulk remains
// block-read. Thus the underlying position proves a single complete member,
// and concatenated members/trailing compressed junk cannot be silently ignored.
public sealed class TailGuardStream:Stream {
  readonly FileStream source;
  public TailGuardStream(FileStream s){source=s;}
  public override int Read(byte[] b,int o,int n){long boundary=Math.Max(0,source.Length-65536);if(source.Position<boundary)n=(int)Math.Min(n,boundary-source.Position);else n=Math.Min(n,1);return source.Read(b,o,n);}
  public override bool CanRead{get{return true;}} public override bool CanSeek{get{return false;}} public override bool CanWrite{get{return false;}}
  public override long Length{get{return source.Length;}}public override long Position{get{return source.Position;}set{throw new NotSupportedException();}}
  public override void Flush(){} public override long Seek(long p,SeekOrigin o){throw new NotSupportedException();}public override void SetLength(long n){throw new NotSupportedException();}public override void Write(byte[] b,int o,int n){throw new NotSupportedException();}
}
public sealed class GzipTokens:IDisposable {
  readonly FileStream file; readonly GZipStream zip; readonly byte[] buffer=new byte[1<<20];
  int pos,len; uint crc=0xffffffff; ulong total;
  static readonly uint[] table=MakeTable(); readonly uint expectedCrc,expectedSize; readonly Limits limits;
  static uint[] MakeTable() { uint[] t=new uint[256]; for(uint i=0;i<256;i++){uint x=i;for(int j=0;j<8;j++)x=(x&1)!=0?0xedb88320^(x>>1):x>>1;t[i]=x;}return t; }
  public GzipTokens(string path,Limits l) {
    limits=l; l.Reserve((1<<20)+4096); file=new FileStream(path,FileMode.Open,FileAccess.Read,FileShare.Read,1<<20);
    if(file.Length<18) throw new Exception("TRUNCATED_GZIP");
    file.Position=file.Length-8; byte[] trailer=new byte[8]; if(file.Read(trailer,0,8)!=8)throw new Exception("GZIP_TRAILER");
    expectedCrc=BitConverter.ToUInt32(trailer,0);expectedSize=BitConverter.ToUInt32(trailer,4);file.Position=0;
    zip=new GZipStream(new TailGuardStream(file),CompressionMode.Decompress,true);
  }
  public int Get() {
    if(pos==len) { limits.Check();try{len=zip.Read(buffer,0,buffer.Length);}catch(InvalidDataException ex){throw new Exception("GZIP_DECOMPRESSION_INVALID: "+ex.Message,ex);}pos=0;if(len==0)return -1;
      for(int i=0;i<len;i++) crc=table[(crc^buffer[i])&255]^(crc>>8); total+=(uint)len;
    } return buffer[pos++];
  }
  public void Finish() {
    if(Get()!=-1)throw new Exception("TRAILING_UNCOMPRESSED_BYTES");
    if(file.Position!=file.Length)throw new Exception("GZIP_COMPRESSED_TRAILING_BYTES_OR_MULTIPLE_MEMBERS");
    if((crc^0xffffffff)!=expectedCrc || unchecked((uint)total)!=expectedSize)throw new Exception("GZIP_CRC_OR_ISIZE_MISMATCH");
  }
  public void Dispose(){zip.Dispose();file.Dispose();}
}
public unsafe sealed class Engine {
  const uint NIL=uint.MaxValue;
  public readonly Config c; public readonly Limits lim;
  readonly JavaScriptSerializer json=new JavaScriptSerializer();
  readonly string configPath; readonly string configHash; bool ownsOutput;
  byte[] mask,lambda,seen; uint[] rank,original,mate,off,adj,branch;
  uint[] ko,ka,km,ke,coreOriginal; byte[] active;
  Blocks<Chain> chains; Blocks<Edge> edges;
  uint branches,kn; long constant,cycles,cycleVertices,residualSelected,fixedEdges,fixedSingles;
  long selectedParentEdges,selectedParentSingles,visits,gains,rejectedLift,roots,rootCutoffs;
  string stopReason="not_searched"; Dictionary<string,object> parentHeader;
  ReadMap sourceOff,sourceAdj;
  readonly List<object> events=new List<object>();
  public Engine(Config config,string path) { c=config;configPath=path;configHash=Sha(path);lim=new Limits();lim.limit=c.memory_limit_bytes;lim.constructionSeconds=c.construction_wall_seconds;json.MaxJsonLength=32*1024*1024; }
  static void Need(bool x,string reason){if(!x)throw new Exception(reason);}
  public static string Sha(string path){using(var s=File.OpenRead(path))using(var h=SHA256.Create())return BitConverter.ToString(h.ComputeHash(s)).Replace("-","").ToLowerInvariant();}
  static bool Bit(byte[] a,uint i){return (a[i>>3]&(1<<(int)(i&7)))!=0;}
  static void Set(byte[] a,uint i,bool value){int b=(int)(i>>3),m=1<<(int)(i&7); if(value)a[b]|=(byte)m;else a[b]&=(byte)~m;}
  static uint Pop(ulong x){x-=((x>>1)&0x5555555555555555UL);x=(x&0x3333333333333333UL)+((x>>2)&0x3333333333333333UL);x=(x+(x>>4))&0x0f0f0f0f0f0f0f0fUL;return (uint)((x*0x0101010101010101UL)>>56);}
  uint Rid(uint u){uint word=u>>6;ulong bits=BitConverter.ToUInt64(mask,(int)(word*8));int b=(int)(u&63);return rank[word]+Pop(bits & (b==0?0:((1UL<<b)-1)));}
  uint[] U(int n){lim.Reserve((long)n*4+32);return new uint[n];}
  byte[] B(long n){Need(n<=int.MaxValue,"BYTE_ARRAY_LENGTH");lim.Reserve(n+32);return new byte[(int)n];}
  void Tick(uint i){if((i&131071)==0)lim.Check();}
  void Phase(string x){lim.phase=x;lim.Check();events.Add(new {phase=x,wall_seconds=lim.wall.Elapsed.TotalSeconds,accounted_bytes=lim.accounted});}
  void CheckPin(Pin p){Need(p!=null,"MISSING_PIN");var f=new FileInfo(p.path);Need(f.Exists&&f.Length==p.bytes,"PIN_SIZE: "+p.path);string hash;
    using(var stream=File.OpenRead(p.path))using(var sha=SHA256.Create()){byte[] buffer=new byte[1<<20];int n;while((n=stream.Read(buffer,0,buffer.Length))!=0){sha.TransformBlock(buffer,0,n,buffer,0);lim.Check();}sha.TransformFinalBlock(new byte[0],0,0);hash=BitConverter.ToString(sha.Hash).Replace("-","").ToLowerInvariant();}
    Need(hash==p.sha256,"PIN_SHA256: "+p.path);lim.Check();}
  public void ValidateConfig(){
    Need(c.schema=="P0198.chain_kernel_config.v1","CONFIG_SCHEMA");
    Need(c.kind=="production"||c.kind=="fixture","CONFIG_KIND");
    string outFull=Path.GetFullPath(c.output_dir);Need(outFull.StartsWith("C:\\",StringComparison.OrdinalIgnoreCase),"OUTPUT_MUST_BE_C");
    for(string check=outFull;check!=null;check=Path.GetDirectoryName(check)){if(Directory.Exists(check))Need((File.GetAttributes(check)&FileAttributes.ReparsePoint)==0,"OUTPUT_REPARSE_POINT");if(check==Path.GetPathRoot(check))break;}
    Need(!Directory.Exists(outFull),"OUTPUT_ALREADY_EXISTS");Directory.CreateDirectory(outFull);ownsOutput=true;
    Need(c.n>0&&c.m>=0&&c.higher>=0&&c.residual_n>=0&&c.residual_n<=c.n,"DIMENSIONS");
    Need(c.memory_limit_bytes>0&&c.memory_limit_bytes<=6L*1024*1024*1024,"MEMORY_CAP_MAX_6GIB");
    Need(c.max_kernel_edges>0&&c.max_kernel_edges<=127&&c.max_original_vertices>1&&c.max_original_vertices<=65536,"PATH_LIMITS");
    Need(c.journal_limit_bytes<=64L*1024*1024&&c.output_limit_bytes<=200L*1024*1024,"OUTPUT_CAPS");
    Need(c.construction_wall_seconds>0&&c.construction_wall_seconds<=900&&c.search_cpu_seconds>=0&&c.search_cpu_seconds<=180,"TIME_CAPS");
    Need(c.per_root_neighbors>0&&c.search_neighbor_limit>0,"SEARCH_CAPS");
    if(c.kind=="fixture")Need(c.n<=10000,"FIXTURE_TOO_LARGE");
    else {
      Need(c.n==214005017&&c.m==232705452&&c.higher==49&&c.residual_n==71527732&&c.residual_m==76397892,"PRODUCTION_DIMENSIONS");
      Need(c.parent.sha256=="7763a5fb8c5c303b448c4c29e1748742c7e69afb5e2029d829e6400eea1f89ab","NORMALIZED_PARENT_REQUIRED");
      Need(c.offsets.sha256=="87efae5dce4aa36d8bf91cb648a52694d07a4ba792aa4c51c7e85c4a59b8cd58"&&c.neighbors.sha256=="2faf0906a23960dbb88c2798bd0de3af31bc92d9874c9aada3bb35360842d796","ORIGINAL_CSR_PINS");
      Need(c.residual.sha256=="efc488344a8acd3af86659d76319114150f2575d476dce7a63adabb603662922","ORIGINAL_RESIDUAL_MASK");
      Need(c.input_sha256=="2ced84826970753f092fe8dd0a32b6715527e2f0a9bfa64e1e8e56934f3bb1af","NATIVE_IDENTITY");
      string[] required={"1d65dc2d248f021b01c0cbdeb97739569375e3442b43c4ba971405a8d654f15b","7efebd667338b66e836b6322126fd61933e0f112f66966b2d4b9bcfbfd4a49f2","a22f353f793de0228cb124deb3454456901497c2f57fa52ec130bad8560b8404","bcba75ef4e2a5e27d9bc83bbe399073495a90376da11ebf46e308990a67d43cb","284506b70a559bdf113fce8dcb851ff1751e4a21ef5f0f2f6956a759670d2b3d","a92781fd2adadaab21474edb13e9d3cdc00032dea4037b496c2cf32f96e01a5a","334b1a714d7d073dd2fd40db145630cd3c3299971fc42574d67cbc869c43b61e","ec0b6c0e36e1cddc3a9e0debbb85057d675ad30f4373198c64d0843c2eee1d02","d504d88d31b8364a60c893ea5d9bf4cb5ee29b4c87dbe41fec09e7be541cc44f","5467552b02c1a3aedbd75c0f5af4bdce08caaa22f16bde7922735d9f51a6beb7","d95ce5efc9721e4d1d54c0f0814d566a488a4e0921cee9d42b4d41fc522b8a39","c7e893f24d3445ae009d576ef15cccefb969cf93d65d9be1b9dc4fa372551c1e"};
      Need(c.evidence!=null,"PRODUCTION_CORE_PARENT_BOUND_LEAF_MANIFEST_EVIDENCE_REQUIRED");foreach(string hash in required){bool found=false;foreach(Pin p in c.evidence)if(p.sha256==hash)found=true;Need(found,"MISSING_REQUIRED_EVIDENCE: "+hash);}
      Need(c.minimum_available_bytes>=8L*1024*1024*1024,"AVAILABLE_RAM_GATE");
      var info=new Microsoft.VisualBasic.Devices.ComputerInfo();Need(info.AvailablePhysicalMemory>=(ulong)c.minimum_available_bytes,"AVAILABLE_PHYSICAL_RAM_BELOW_GATE");
      Need(new DriveInfo("C").AvailableFreeSpace>=8L*1024*1024*1024+c.output_limit_bytes+c.journal_limit_bytes+64L*1024*1024,"C_FREE_SPACE_BELOW_8GIB_PLUS_OUTPUT_RESERVE");
    }
    Need(c.offsets.bytes==4L*(c.n+1)&&c.neighbors.bytes==4L*c.m&&c.residual.bytes==(c.n+7L)/8,"INPUT_SIZES");
    Need(Sha(System.Reflection.Assembly.GetExecutingAssembly().Location)==c.engine_binary.sha256,"EXECUTED_BINARY_PIN");
    // Conservative allowance for CLR/serializer/hash buffers, array headers,
    // temporary objects and inflater state, in addition to charged payloads.
    lim.Reserve(128L*1024*1024);
    Phase("hash_all_direct_inputs_and_small_evidence");
    CheckPin(c.engine_source);CheckPin(c.engine_binary);CheckPin(c.offsets);CheckPin(c.neighbors);CheckPin(c.residual);CheckPin(c.parent);
    Need(c.evidence!=null,"EVIDENCE_REQUIRED");foreach(Pin p in c.evidence)CheckPin(p);
  }
  void LoadMask(){
    Phase("load_complete_residual_identity");mask=B(((c.n+63L)/64)*8);using(var f=File.OpenRead(c.residual.path)){int at=0;while(at<c.residual.bytes){int z=f.Read(mask,at,(int)Math.Min(1<<20,c.residual.bytes-at));Need(z>0,"MASK_EOF");at+=z;lim.Check();}}
    if((c.n&7)!=0)Need((mask[(c.n-1)>>3]>> (c.n&7))==0,"MASK_PADDING");
    rank=U(mask.Length/8+1);uint count=0;for(int i=0;i<mask.Length/8;i++){rank[i]=count;count+=Pop(BitConverter.ToUInt64(mask,i*8));Tick((uint)i);}rank[rank.Length-1]=count;Need(count==c.residual_n,"RESIDUAL_CARDINALITY");
    original=U(c.residual_n);uint r=0;for(uint u=0;u<c.n;u++){if(Bit(mask,u))original[r++]=u;Tick(u);}mate=U(c.residual_n);branch=U(c.residual_n);for(int i=0;i<mate.Length;i++)mate[i]=NIL;
  }
  void LoadLambda(){
    Phase("load_complete_normalized_lambda_crc_eof");long cols=(long)c.n+c.m+c.higher;lambda=B((cols+7)/8);
    using(var t=new GzipTokens(c.parent.path,lim)){
      const string marker=",\"variables\":{\"lambda\":[";var pre=new StringBuilder();int match=0;
      while(match<marker.Length){int b=t.Get();Need(b>=0&&b<128,"LAMBDA_HEADER_ASCII_EOF");pre.Append((char)b);Need(pre.Length<=131072,"LAMBDA_HEADER_LIMIT");match=b==marker[match]?match+1:(b==marker[0]?1:0);}
      string h=pre.ToString();h=h.Substring(0,h.Length-marker.Length)+"}";parentHeader=json.Deserialize<Dictionary<string,object>>(h);
      Need(Convert.ToInt64(parentHeader["objective_value"])==c.parent_objective,"PARENT_OBJECTIVE_HEADER");Need((string)parentHeader["input_sha256"]==c.input_sha256,"PARENT_NATIVE_SHA_HEADER");
      for(uint i=0;i<cols;i++){int b=t.Get();Need(b=='0'||b=='1',"NONBINARY_OR_NONCANONICAL_LAMBDA");if(b=='1')Set(lambda,i,true);Need(t.Get()==(i+1==cols?']':','),"LAMBDA_COLUMN_COUNT_OR_SEPARATOR");Tick(i);}
      Need(t.Get()=='}'&&t.Get()=='}',"LAMBDA_EXACT_TAIL");t.Finish();
    }
    for(uint j=(uint)(c.n+c.m);j<cols;j++)Need(!Bit(lambda,j),"HIGHER_CLIQUE_COLUMN_NONZERO");
  }
  void Cover(byte[] coverage,uint v){Need(!Bit(coverage,v),"PARENT_DUPLICATE_ROW_COVERAGE");Set(coverage,v,true);}
  void BuildResidual(){
    Phase("full_original_csr_validate_parent_and_count_residual");sourceOff=new ReadMap(c.offsets,lim);sourceAdj=c.m==0?null:new ReadMap(c.neighbors,lim);
    uint* so=sourceOff.Data;uint* sa=sourceAdj==null?null:sourceAdj.Data;Need(so[0]==0&&so[c.n]==c.m,"CSR_ENDPOINTS");byte[] cover=B((c.n+7L)/8);
    for(uint u=0;u<c.n;u++){if(Bit(lambda,u)){Cover(cover,u);selectedParentSingles++;if(!Bit(mask,u))fixedSingles++;}Tick(u);}
    long redges=0;
    for(uint u=0;u<c.n;u++){
      Need(so[u]<=so[u+1]&&so[u+1]<=c.m,"CSR_OFFSET_MONOTONIC");bool ru=Bit(mask,u);uint a=ru?Rid(u):NIL,prev=u;
      for(uint j=so[u];j<so[u+1];j++){
        uint v=sa[j];Need(v>prev&&v<c.n,"CSR_NOT_SORTED_SIMPLE_UPPER");prev=v;bool rv=Bit(mask,v);uint b=rv?Rid(v):NIL;
        if(ru&&rv){branch[a]++;branch[b]++;redges++;}
        if(Bit(lambda,(uint)c.n+j)){Cover(cover,u);Cover(cover,v);selectedParentEdges++;Need(ru==rv,"PARENT_MATCH_CROSSES_FIXED_RESIDUAL_BOUNDARY");if(ru){mate[a]=b;mate[b]=a;residualSelected++;}else fixedEdges++;}
      }Tick(u);
    }
    for(uint u=0;u<c.n;u++){Need(Bit(cover,u),"PARENT_UNCOVERED_ORIGINAL_ROW");Tick(u);}
    Need(selectedParentEdges+selectedParentSingles==c.parent_objective,"PARENT_EXACT_OBJECTIVE");Need(redges==c.residual_m,"RESIDUAL_EDGE_CARDINALITY");
    if(c.kind=="production")Need(fixedEdges==71108581&&fixedSingles==260123&&residualSelected==35639296,"FIXED_REDUCTION_PARENT_COUNTS");
    // The memory ledger deliberately keeps temporary coverage storage charged.
    off=U(c.residual_n+1);ulong total=0;for(int i=0;i<c.residual_n;i++){off[i]=(uint)total;total+=branch[i];Need(total<=int.MaxValue,"RESIDUAL_CSR_ARRAY_BOUND");branch[i]=off[i];Tick((uint)i);}off[c.residual_n]=(uint)total;adj=U((int)total);
    Phase("build_complete_compact_residual_csr");
    for(uint u=0;u<c.n;u++){if(Bit(mask,u)){uint a=Rid(u);for(uint j=so[u];j<so[u+1];j++){uint v=sa[j];if(Bit(mask,v)){uint b=Rid(v);adj[branch[a]++]=b;adj[branch[b]++]=a;}}}Tick(u);}
    for(uint r=0;r<c.residual_n;r++){Need(branch[r]==off[r+1],"RESIDUAL_CSR_FILL");branch[r]=NIL;Tick(r);}
  }
  uint Degree(uint v){return off[v+1]-off[v];}
  uint Next(uint previous,uint current){Need(Degree(current)==2,"CHAIN_INTERNAL_DEGREE");uint a=adj[off[current]],b=adj[off[current]+1];Need(a==previous||b==previous,"CHAIN_PREDECESSOR");return a==previous?b:a;}
  void AddEdge(uint a,uint b,uint chain,bool selected,List<uint> selectedIds){Need(a!=b,"KERNEL_SELF_LOOP");uint id=edges.Add(new Edge{A=a,B=b,Chain=chain});if(selected)selectedIds.Add(id);}
  void BuildKernel(){
    Phase("decompose_all_chains_cycles_and_map_current_matching");chains=new Blocks<Chain>(lim,32);edges=new Blocks<Edge>(lim,12);seen=B((c.residual_n+7L)/8);
    for(uint v=0;v<c.residual_n;v++){if(Degree(v)!=2)branch[v]=branches++;Tick(v);}kn=branches;
    // Selected IDs have a strict known upper bound; the ledger charges its full
    // capacity up front. No unbounded List growth or duplicate mate copy.
    lim.Reserve(residualSelected*4+64);var selectedIds=new List<uint>((int)residualSelected);
    long decomposedEdges=0,internalVertices=0;
    for(uint a=0;a<c.residual_n;a++){
      if(branch[a]==NIL){Tick(a);continue;}
      for(uint j=off[a];j<off[a+1];j++){
        uint first=adj[j];
        if(branch[first]!=NIL){if(a>first)continue;uint id=chains.Add(new Chain{A=a,B=first,First=NIL,Last=NIL,K=0,Dummy=NIL,Unmatched=NIL});AddEdge(branch[a],branch[first],id,mate[a]==first,selectedIds);decomposedEdges++;continue;}
        if(Bit(seen,first))continue;
        uint previous=a,current=first,last=NIL,k=0,unmatched=NIL,unmatchedPrevious=NIL,unmatchedCount=0;
        while(branch[current]==NIL){Need(!Bit(seen,current),"CHAIN_INTERIORS_OVERLAP");Set(seen,current,true);k++;if(mate[current]==NIL){unmatched=current;unmatchedPrevious=previous;unmatchedCount++;}last=current;uint next=Next(previous,current);previous=current;current=next;Tick(k);}
        uint b=current;bool left=mate[a]==first,right=mate[b]==last;uint dummy=NIL;bool selected=false,selectRight=false;
        if((k&1)==0){Need(!left&&!right || a!=b&&left&&right,"PARENT_NOT_NORMALIZED_EVEN_BOUNDARIES");Need(unmatchedCount==0,"PARENT_NOT_NORMALIZED_EVEN_INTERIOR");selected=left;}
        else {Need(!(left&&right),"PARENT_NOT_NORMALIZED_ODD_TWO_BOUNDARIES");Need(unmatchedCount==((left||right)?0:1),"PARENT_NOT_NORMALIZED_ODD_INTERIOR");dummy=kn++;selected=left||right;selectRight=right;}
        uint ci=chains.Add(new Chain{A=a,B=b,First=first,Last=last,K=k,Dummy=dummy,Unmatched=unmatched,UnmatchedPrevious=unmatchedPrevious});
        if((k&1)==0){if(a!=b)AddEdge(branch[a],branch[b],ci,selected,selectedIds);}
        else {AddEdge(branch[a],dummy,ci,selected&&(!selectRight||a==b),selectedIds);if(a!=b)AddEdge(branch[b],dummy,ci,selected&&selectRight,selectedIds);}
        constant+=k/2;internalVertices+=k;decomposedEdges+=k+1;
      }Tick(a);
    }
    for(uint start=0;start<c.residual_n;start++){
      if(branch[start]!=NIL||Bit(seen,start)){Tick(start);continue;}
      uint previous=start,current=adj[off[start]],length=1,unmatched=mate[start]==NIL?1U:0U;Set(seen,start,true);
      while(current!=start){Need(branch[current]==NIL&&!Bit(seen,current),"PURE_CYCLE_OVERLAP");Set(seen,current,true);length++;if(mate[current]==NIL)unmatched++;uint next=Next(previous,current);previous=current;current=next;Tick(length);}
      Need(length>=3&&unmatched==(length&1),"PARENT_NOT_MAXIMUM_ON_PURE_CYCLE");cycles++;cycleVertices+=length;decomposedEdges+=length;internalVertices+=length;constant+=length/2;
    }
    Need(internalVertices+branches==c.residual_n&&decomposedEdges==c.residual_m,"COMPLETE_CHAIN_EDGE_VERTEX_PARTITION");
    Need(constant+selectedIds.Count==residualSelected,"EXACT_PARENT_KERNEL_CARDINALITY");
    Phase("build_complete_kernel_csr_and_mate");Need(kn<=int.MaxValue&&2L*edges.Count<=int.MaxValue,"KERNEL_ARRAY_BOUND");
    ko=U((int)kn+1);km=U((int)kn);ke=U((int)kn);coreOriginal=U((int)kn);active=B(kn);
    for(uint v=0;v<kn;v++){km[v]=ke[v]=coreOriginal[v]=NIL;Tick(v);}
    for(uint v=0;v<c.residual_n;v++){if(branch[v]!=NIL)coreOriginal[branch[v]]=v;Tick(v);}
    for(uint e=0;e<edges.Count;e++){Edge x=edges[e];ko[x.A+1]++;ko[x.B+1]++;Tick(e);}
    for(uint v=1;v<=kn;v++){ko[v]+=ko[v-1];Tick(v);}ka=U((int)(2*edges.Count));
    // Reuse km as adjacency cursor before populating the matching.
    for(uint v=0;v<kn;v++)km[v]=ko[v];
    for(uint e=0;e<edges.Count;e++){Edge x=edges[e];ka[km[x.A]++]=e;ka[km[x.B]++]=e;Tick(e);}
    for(uint v=0;v<kn;v++)km[v]=NIL;
    foreach(uint e in selectedIds){Edge x=edges[e];Need(km[x.A]==NIL&&km[x.B]==NIL,"PROJECTED_KERNEL_MATCH_CONFLICT");km[x.A]=x.B;km[x.B]=x.A;ke[x.A]=ke[x.B]=e;}
    for(uint r=0;r<c.residual_n;r++)if(branch[r]!=NIL)Need((mate[r]==NIL)==(km[branch[r]]==NIL),"BRANCH_PARENT_MAPPING");
    lim.Check();lim.construction=false;
  }
  uint Other(Edge e,uint v){Need(e.A==v||e.B==v,"KERNEL_EDGE_ENDPOINT");return e.A==v?e.B:e.A;}
  bool Adjacent(uint a,uint b){uint lo=off[a],hi=off[a+1];while(lo<hi){uint mid=lo+(hi-lo)/2,v=adj[mid];if(v<b)lo=mid+1;else hi=mid;}return lo<off[a+1]&&adj[lo]==b;}
  void Append(List<uint> path,uint v){if(path.Count>0&&path[path.Count-1]==v)return;Need(path.Count<c.max_original_vertices,"LIFT_PATH_VERTEX_LIMIT");path.Add(v);}
  // Walk a chain without materializing its full vertex list. For an unmatched
  // dummy endpoint start/stop at its unique unmatched internal original vertex.
  void Segment(List<uint> path,Chain ch,uint fromBranch,uint toBranch,bool fromDummy,bool toDummy){
    uint start,end,previous,current;
    if(!fromDummy){start=fromBranch;end=toDummy?ch.Unmatched:toBranch;previous=start;current=start==ch.A?ch.First:ch.Last;if(ch.K==0)current=toBranch;Append(path,start);}
    else {
      start=ch.Unmatched;end=toBranch;Need(start!=NIL,"UNMATCHED_DUMMY_HAS_NO_ORIGINAL_VERTEX");
      // Find the direction toward the selected branch. Returning chains use
      // the A-side orientation consistently. Both parity-compatible routes
      // are valid; this choice does not create a self-loop.
      uint p=ch.UnmatchedPrevious;Need(p!=NIL,"UNMATCHED_DUMMY_PREDECESSOR");
      previous=start;current=(toBranch==ch.A)?p:Next(p,start);Append(path,start);
    }
    uint steps=0;while(true){Append(path,current);if(current==end)break;Need(++steps<=ch.K+1,"LIFT_CHAIN_WALK");uint next=Next(previous,current);previous=current;current=next;}
  }
  List<uint> Lift(List<uint> vs,List<uint> es){
    var result=new List<uint>();int i=0;
    while(i<es.Count){Edge e=edges[es[i]];Chain ch=chains[e.Chain];uint a=vs[i],b=vs[i+1];
      if((ch.K&1)==0){Segment(result,ch,coreOriginal[a],coreOriginal[b],false,false);i++;}
      else if(a==ch.Dummy){Need(i==0,"ODD_DUMMY_UNPAIRED_INTERNAL");Segment(result,ch,NIL,coreOriginal[b],true,false);i++;}
      else if(b==ch.Dummy){
        if(i+1==es.Count){Segment(result,ch,coreOriginal[a],NIL,false,true);i++;}
        else {Need(edges[es[i+1]].Chain==e.Chain&&vs[i+2]!=a,"ODD_DUMMY_CHAIN_IDENTITY");Segment(result,ch,coreOriginal[a],coreOriginal[vs[i+2]],false,false);i+=2;}
      }else throw new Exception("ODD_EDGE_WITHOUT_DUMMY");
    }
    Need(result.Count>=2&&(result.Count&1)==0,"ORIGINAL_AUGMENTING_PATH_ODD_EDGE_LENGTH");var unique=new HashSet<uint>();
    for(int j=0;j<result.Count;j++){uint v=result[j];Need(unique.Add(v),"LIFT_NOT_SIMPLE");if(j+1<result.Count){uint w=result[j+1];Need(Adjacent(v,w),"LIFT_NONEDGE");Need((mate[v]==w)==((j&1)==1),"LIFT_NOT_ALTERNATING");}}
    Need(mate[result[0]]==NIL&&mate[result[result.Count-1]]==NIL,"LIFT_ENDPOINT_NOT_FREE");return result;
  }
  void Apply(List<uint> vs,List<uint> es,List<uint> path,BinaryWriter journal){
    long bytes=4L*(path.Count+1);Need(journal.BaseStream.Position+bytes<=c.journal_limit_bytes,"JOURNAL_LIMIT");
    journal.Write((uint)path.Count);foreach(uint r in path)journal.Write(original[r]);journal.Flush();((FileStream)journal.BaseStream).Flush(true);
    for(int i=0;i<path.Count;i+=2){mate[path[i]]=path[i+1];mate[path[i+1]]=path[i];}
    for(int i=0;i<vs.Count;i+=2){uint a=vs[i],b=vs[i+1];km[a]=b;km[b]=a;ke[a]=ke[b]=es[i];}
    gains++;
  }
  double Cpu(){return Process.GetCurrentProcess().TotalProcessorTime.TotalSeconds;}
  void Search(){
    Phase("bounded_kernel_search_with_original_path_validation");double started=Cpu();stopReason="bounded_root_pass_complete_not_optimality";
    // At most 128 kernel vertices and 65536 original vertices per live search;
    // charge scratch space conservatively, including HashSet and journal buffer.
    lim.Reserve(16L*c.max_original_vertices+4*1024*1024);
    using(var fs=new FileStream(Path.Combine(c.output_dir,"augmenting_paths.u32journal"),FileMode.CreateNew,FileAccess.Write,FileShare.Read))
    using(var journal=new BinaryWriter(fs)){
      for(uint root=0;root<kn;root++){
        if(Cpu()-started>=c.search_cpu_seconds){stopReason="search_cpu_limit";break;}
        if(visits>=c.search_neighbor_limit){stopReason="search_neighbor_limit";break;}
        if(km[root]!=NIL)continue;roots++;
        var vs=new List<uint>{root};var es=new List<uint>();var cursors=new List<uint>{ko[root]};active[root]=1;int rootVisits=0;bool done=false;
        while(vs.Count>0&&!done){
          uint v=vs[vs.Count-1];int depth=cursors.Count-1;
          if((visits&4095)==0){lim.Check();if(Cpu()-started>=c.search_cpu_seconds){stopReason="search_cpu_limit";done=true;break;}}
          if(visits>=c.search_neighbor_limit){stopReason="search_neighbor_limit";done=true;break;}
          if(rootVisits>=c.per_root_neighbors){rootCutoffs++;break;}
          if(cursors[depth]>=ko[v+1]||es.Count>=c.max_kernel_edges){
            if(vs.Count==1)break;
            active[vs[vs.Count-1]]=active[vs[vs.Count-2]]=0;vs.RemoveRange(vs.Count-2,2);es.RemoveRange(es.Count-2,2);cursors.RemoveAt(depth);continue;
          }
          uint ei=ka[cursors[depth]];cursors[depth]++;visits++;rootVisits++;if(ei==ke[v])continue;
          uint w=Other(edges[ei],v);if(active[w]!=0)continue;
          if(km[w]==NIL){
            vs.Add(w);es.Add(ei);List<uint> path=null;
            try{path=Lift(vs,es);}catch(Exception ex){if(ex.Message=="LIFT_PATH_VERTEX_LIMIT")rejectedLift++;else throw;}
            if(path!=null){if(fs.Position+4L*(path.Count+1)>c.journal_limit_bytes){stopReason="journal_limit";done=true;}else {Apply(vs,es,path,journal);done=true;}}
            vs.RemoveAt(vs.Count-1);es.RemoveAt(es.Count-1);
          }else if(es.Count+2<c.max_kernel_edges){uint z=km[w];if(active[z]!=0)continue;active[w]=active[z]=1;vs.Add(w);vs.Add(z);es.Add(ei);es.Add(ke[w]);cursors.Add(ko[z]);}
        }
        foreach(uint v in vs)active[v]=0;
        if(stopReason!="bounded_root_pass_complete_not_optimality")break;
      }
    }
  }
  void Export(){
    if(gains==0)return;
    Need(c.parent_objective-gains>=c.lower_bound,"CANDIDATE_OBJECTIVE_BELOW_CERTIFIED_GLOBAL_BOUND");
    Phase("write_complete_original_lambda_candidate");uint* so=sourceOff.Data;uint* sa=sourceAdj==null?null:sourceAdj.Data;
    for(uint r=0;r<c.residual_n;r++){Set(lambda,original[r],mate[r]==NIL);Tick(r);}
    long afterEdges=0;
    for(uint u=0;u<c.n;u++){if(Bit(mask,u)){uint a=Rid(u);if(mate[a]!=NIL){Need(mate[mate[a]]==a&&Adjacent(a,mate[a]),"FINAL_RESIDUAL_MATCHING");if(a<mate[a])afterEdges++;}
      for(uint j=so[u];j<so[u+1];j++){uint v=sa[j];if(Bit(mask,v))Set(lambda,(uint)c.n+j,mate[a]==Rid(v));}}
      Tick(u);
    }
    Need(afterEdges==residualSelected+gains,"FINAL_MATCHING_CARDINALITY");
    var header=new Dictionary<string,object>();header["instance_id"]=c.kind=="production"?"I011":"fixture";header["status"]="Feasible";header["objective_value"]=c.parent_objective-gains;header["optimality_proven"]=false;header["valid_global_lower_bound"]=c.lower_bound;header["input_sha256"]=c.input_sha256;
    header["solver_metadata"]=new {method="normalized-parent degree-2 matching kernel; bounded simple original alternating paths",scope="singleton/edge subclass; all higher columns preserved zero; no full-clique or matching optimality claim",original_model_variables=(long)c.n+c.m+c.higher,original_linear_constraints=c.n,parent_sha256=c.parent.sha256,config_sha256=configHash,producer=c.engine_source,executable=c.engine_binary,journal_sha256=Sha(Path.Combine(c.output_dir,"augmenting_paths.u32journal")),augmentations=gains};
    string h=json.Serialize(header);byte[] prefix=Encoding.UTF8.GetBytes(h.Substring(0,h.Length-1)+",\"variables\":{\"lambda\":[");
    string tmp=Path.Combine(c.output_dir,"solution.json.gz.part"),final=Path.Combine(c.output_dir,"solution.json.gz");
    using(var f=new FileStream(tmp,FileMode.CreateNew,FileAccess.Write,FileShare.Read)){
      using(var gz=new GZipStream(f,CompressionMode.Compress,true)){
        gz.Write(prefix,0,prefix.Length);byte[] buf=new byte[1<<20];int at=0;long cols=(long)c.n+c.m+c.higher;
        for(uint i=0;i<cols;i++){buf[at++]=Bit(lambda,i)?(byte)'1':(byte)'0';buf[at++]=(i+1==cols)?(byte)']':(byte)',';if(at==buf.Length){gz.Write(buf,0,at);at=0;Need(f.Length<=c.output_limit_bytes,"CANDIDATE_COMPRESSED_LIMIT");lim.Check();}}
        if(at>0)gz.Write(buf,0,at);gz.WriteByte((byte)'}');gz.WriteByte((byte)'}');
      }f.Flush(true);Need(f.Length<=c.output_limit_bytes,"CANDIDATE_COMPRESSED_LIMIT");
    }File.Move(tmp,final);
  }
  object FixtureState(){
    if(c.kind!="fixture")return null;var ch=new List<object>();for(uint i=0;i<chains.Count;i++){Chain x=chains[i];ch.Add(new {a=x.A,b=x.B,first=x.First,last=x.Last,k=x.K,dummy=x.Dummy,unmatched=x.Unmatched,unmatched_previous=x.UnmatchedPrevious});}
    var ee=new List<object>();for(uint i=0;i<edges.Count;i++){Edge x=edges[i];ee.Add(new {a=x.A,b=x.B,chain=x.Chain,selected=ke[x.A]==i});}
    return new {residual_original=original,final_residual_mate=mate,branches=branches,kernel_vertices=kn,constant=constant,chains=ch,edges=ee,cycles=cycles,cycle_vertices=cycleVertices};
  }
  public void Run(){
    ValidateConfig();LoadMask();LoadLambda();BuildResidual();BuildKernel();double built=lim.wall.Elapsed.TotalSeconds;Search();Export();
    string solution=Path.Combine(c.output_dir,"solution.json.gz");var report=new {schema="P0198.chain_kernel_candidate.v1",status=gains>0?"CANDIDATE_REQUIRES_INDEPENDENT_FULL_ORIGINAL_VERIFICATION":"COMPLETE_KERNEL_BOUNDED_SEARCH_NO_IMPROVEMENT",new_instance=false,registered=false,optimality_proven=false,config_path=configPath,config_sha256=configHash,producer=c.engine_source,executable=c.engine_binary,parent=c.parent,input_sha256=c.input_sha256,original_vertices=c.n,original_edges=c.m,original_variables=(long)c.n+c.m+c.higher,all_parent_columns_loaded=true,parent_gzip_crc_eof=true,all_original_rows_covered=true,complete_residual_graph=true,complete_chain_partition=true,residual_vertices=c.residual_n,residual_edges=c.residual_m,branch_vertices=branches,chains=chains.Count,cycles=cycles,pure_cycle_vertices=cycleVertices,kernel_vertices=kn,kernel_edges=edges.Count,matching_constant=constant,parent_objective=c.parent_objective,objective=c.parent_objective-gains,valid_global_lower_bound=c.lower_bound,augmentations=gains,search_roots=roots,neighbor_visits=visits,per_root_budget_cutoffs=rootCutoffs,overlong_original_paths_rejected=rejectedLift,stop_reason=stopReason,construction_wall_seconds=built,total_wall_seconds=lim.wall.Elapsed.TotalSeconds,memory_accounted_peak_bytes=lim.peakAccounted,memory_limit_bytes=lim.limit,process_peak_working_set_bytes=Process.GetCurrentProcess().PeakWorkingSet64,journal=new Pin{path=Path.Combine(c.output_dir,"augmenting_paths.u32journal"),bytes=new FileInfo(Path.Combine(c.output_dir,"augmenting_paths.u32journal")).Length,sha256=Sha(Path.Combine(c.output_dir,"augmenting_paths.u32journal"))},solution=File.Exists(solution)?new Pin{path=solution,bytes=new FileInfo(solution).Length,sha256=Sha(solution)}:null,fixture=FixtureState(),phases=events,acceptance="Producer evidence only. Requires independent complete original constraint/column and journal verification before registration."};
    WriteNew(Path.Combine(c.output_dir,"candidate.json"),json.Serialize(report));
  }
  public static void WriteNew(string path,string value){using(var f=new FileStream(path,FileMode.CreateNew,FileAccess.Write,FileShare.Read))using(var w=new StreamWriter(f,new UTF8Encoding(false))){w.Write(value);w.Write('\n');}}
  public void Failure(Exception ex){if(!ownsOutput||!Directory.Exists(c.output_dir))return;string p=Path.Combine(c.output_dir,"failure.json");if(File.Exists(p))return;WriteNew(p,json.Serialize(new {status="FAILED_CLOSED_NO_ACCEPTED_PARTIAL_GRAPH_OR_CANDIDATE",phase=lim.phase,error=ex.Message,detail=ex.ToString(),elapsed_seconds=lim.wall.Elapsed.TotalSeconds,accounted_bytes=lim.accounted,peak_working_set_bytes=Process.GetCurrentProcess().PeakWorkingSet64,config_sha256=configHash,registered=false}));}
  public void Dispose(){if(sourceAdj!=null)sourceAdj.Dispose();if(sourceOff!=null)sourceOff.Dispose();}
  public static int Main(string[] args){Engine e=null;try{if(args.Length!=1)throw new Exception("Usage: ChainKernel.exe CONFIG.json");var j=new JavaScriptSerializer();j.MaxJsonLength=32*1024*1024;Config c=j.Deserialize<Config>(File.ReadAllText(args[0],Encoding.UTF8));e=new Engine(c,args[0]);e.Run();Console.WriteLine("COMPLETE: "+Path.Combine(c.output_dir,"candidate.json"));return 0;}catch(Exception ex){if(e!=null)e.Failure(ex);Console.Error.WriteLine(ex.ToString());return 2;}finally{if(e!=null)e.Dispose();}}
}
