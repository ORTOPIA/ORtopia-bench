"""Integer-second motion along symmetric measured links."""
import heapq
class Network:
    def __init__(self,links):
        self.graph={};self.dist={};self.hop={}
        for a,b,_,t in links:
            assert t>0
            self.graph.setdefault(a,{})[b]=t;self.graph.setdefault(b,{})[a]=t
        for dest in self.graph:
            known={dest:0};q=[(0,dest)]
            while q:
                length,a=heapq.heappop(q)
                if known[a]!=length:continue
                for b,w in self.graph[a].items():
                    if length+w<known.get(b,10**16):
                        known[b]=length+w;heapq.heappush(q,(length+w,b))
            for a,value in known.items():
                self.dist[a,dest]=value
                if a!=dest:self.hop[a,dest]=min(b for b,w in self.graph[a].items() if known[b]+w==value)
    def endpoint(self,pos,dest):
        a,b,x=pos
        if a==b:return self.dist[a,dest],a,0
        w=self.graph[a][b]
        return min((x+self.dist[a,dest],a,x),(w-x+self.dist[b,dest],b,w-x))
    def progress(self,pos,dest,budget):
        length,start,until=self.endpoint(pos,dest)
        if budget>=length:return dest,dest,0
        a,b,x=pos
        if budget<until:return a,b,x+(-budget if start==a else budget)
        budget-=until
        while budget:
            nxt=self.hop[start,dest];w=self.graph[start][nxt]
            if budget<w:return start,nxt,budget
            budget-=w;start=nxt
        return start,start,0
