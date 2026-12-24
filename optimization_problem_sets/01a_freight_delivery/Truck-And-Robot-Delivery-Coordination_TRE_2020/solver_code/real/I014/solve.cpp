#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>
using namespace std;
using Tick = int64_t;
constexpr Tick INF = numeric_limits<Tick>::max()/8;
int bit_for(int v) { return v ? 1<<(v-1) : 0; }
int first_vertex(int mask) { return countr_zero((unsigned)mask)+1; }
int main() {
    ifstream in("arcs.txt");
    int n; Tick service, handoff, scale;
    if (!(in >> n >> service >> handoff >> scale) || n!=13) return 2;
    const int width=n+1, states=1<<n, full=states-1;
    vector<vector<Tick>> truck(width,vector<Tick>(width)),robot=truck;
    for (auto *matrix:{&truck,&robot})
        for (auto &row:*matrix) for (auto &v:row) if (!(in>>v) || v<0) return 2;
    auto idx=[&](int s,int e,int sets) {return (s*width+e)*states+sets;};
    vector<Tick> path(width*width*states,INF),op=path;
    vector<int8_t> next_customer(path.size(),-1),bot(path.size(),-1);
    for (int I=0;I<states;++I) for(int s=0;s<width;++s) {
        if(I & bit_for(s)) continue;
        for (int e=0;e<width;++e) {
            if ((I & bit_for(e)) || (s==e && s!=0)) continue;
            int pos=idx(s,e,I);
            if(!I) path[pos]=truck[s][e];
            for (int bs=I;bs;bs&=bs-1) {
                int v=first_vertex(bs);
                Tick cost=truck[s][v]+path[idx(v,e,I^bit_for(v))];
                if(cost<path[pos]) {path[pos]=cost;next_customer[pos]=v;}
            }
            op[pos]=path[pos]+(popcount((unsigned)I)+(e!=0))*service;
            bot[pos]=0;
            for(int bs=I;bs;bs&=bs-1) {
                int v=first_vertex(bs);
                Tick T=path[idx(s,e,I^bit_for(v))]+(popcount((unsigned)I)-1+(e!=0))*service;
                Tick R=robot[s][v]+robot[v][e]+service+handoff;
                if(max(T,R)<op[pos]) {op[pos]=max(T,R);bot[pos]=v;}
            }
        }
    }
    auto state=[&](int s,int R){return R*width+s;};
    vector<Tick> cost(states*width,INF);
    vector<int> end(states*width,-1),inside(states*width,-1);
    for(int R=0;R<states;++R) for(int s=0;s<width;++s) {
        if((bit_for(s)&R) || (s==0 && R!=full)) continue;
        int k=state(s,R);
        cost[k]=op[idx(s,0,R)];end[k]=0;inside[k]=R;
        for(int bs=R;bs;bs&=bs-1) {
            int e=first_vertex(bs),avail=R^bit_for(e);
            for(int I=avail;;I=(I-1)&avail) {
                Tick trial=op[idx(s,e,I)]+cost[state(e,avail^I)];
                if(trial<cost[k]) {cost[k]=trial;end[k]=e;inside[k]=I;}
                if(!I) break;
            }
        }
    }
    ofstream cert("potentials.txt");
    for(int R=0;R<states;++R) {
        for(int s=0;s<width;++s) cert<<(s?" ":"")<<(cost[state(s,R)]==INF?-1:cost[state(s,R)]);
        cert<<'\n';
    }
    ofstream out("solution.json");
    out<<"{\n  \"floor_model_optimum_ticks\": "<<cost[state(0,full)]<<",\n  \"ticks_per_second\": "<<scale<<",\n  \"operations\": [\n";
    int s=0,R=full;
    do {
        int k=state(s,R),e=end[k],I=inside[k],v=bot[idx(s,e,I)],H=I^bit_for(v);
        out<<"    {\"start\": "<<s<<", \"end\": "<<e<<", \"truck_internal\": [";
        int cur=s;bool first=true;
        while(H) {
            int next=next_customer[idx(cur,e,H)];
            if(next<=0) return 3;
            out<<(first?"":", ")<<next;first=false;cur=next;H^=bit_for(next);
        }
        out<<"], \"robot\": [";if(v)out<<v;
        out<<"]}";R^=I|bit_for(e);s=e;if(s) out<<",";out<<"\n";
    } while(s);
    if(R) return 4;
    out<<"  ]\n}\n";
    return 0;
}
