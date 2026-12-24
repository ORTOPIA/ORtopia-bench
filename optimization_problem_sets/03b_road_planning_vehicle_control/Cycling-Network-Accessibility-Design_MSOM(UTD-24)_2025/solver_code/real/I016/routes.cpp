// Exact integer shortest-path utilities for the separately materialized Toronto cohort.
#include <algorithm>
#include <fstream>
#include <set>
#include <iostream>
#include <queue>
#include <string>
#include <vector>
using namespace std;
using I=long long; constexpr I H=30000000000000000LL, INF=H+1;
struct Arc{int u,v,p; I ticks;};using Pair=pair<I,int>;
struct Search{vector<I> d;vector<int> previous;};
Search search(int s,const vector<Arc>& E,const vector<vector<int>>& by,bool opened){
    Search r{vector<I>(by.size(),INF),vector<int>(by.size(),-1)};
    priority_queue<Pair,vector<Pair>,greater<Pair>> queue;r.d[s]=0;queue.emplace(0,s);
    while(!queue.empty()){
        auto [du,u]=queue.top();queue.pop();if(du!=r.d[u])continue;
        for(int i:by[u]){
            const auto& a=E[i];if(a.p==-2 || (!opened && a.p>=0))continue;
            I nd=du+a.ticks;
            if(nd<=H && nd<r.d[a.v]){r.d[a.v]=nd;r.previous[a.v]=i;queue.emplace(nd,a.v);}
        }
    }
    return r;
}
int main(int argc,char**argv){
    if(argc!=2||string(argv[1])!="cohort" && string(argv[1])!="solve" && string(argv[1])!="selected" && string(argv[1])!="baseline")return 2;
    bool prep=string(argv[1])=="cohort";ifstream nodes("vertices.tsv"),arcs("arcs.tsv");
    vector<int> das,jobs,centroids;long id;int areas,j;
    while(nodes>>id>>areas>>j){if(areas)centroids.push_back(das.size());das.push_back(areas);jobs.push_back(j);}
    vector<Arc> E;vector<vector<int>> adj(das.size());int u,v,p;I t;
    set<int> selected;int candidate;ifstream sf("selected.txt");while(sf>>candidate)selected.insert(candidate);
    while(arcs>>u>>v>>t>>p){if(string(argv[1])=="selected" && p>=0 && !selected.count(p))p=-2;adj[u].push_back(E.size());E.push_back({u,v,p,t});}
    if(E.empty()||centroids.empty())return 3;
    vector<vector<int>> dest(das.size());
    if(!prep){ifstream pairs("od.tsv");int a,b;while(pairs>>a>>b)dest[a].push_back(b);}
    for(int s:centroids){
        if(!prep && dest[s].empty())continue;
        auto newer=search(s,E,adj,string(argv[1])!="baseline");
        if(prep){
            auto old=search(s,E,adj,false);
            for(int z:centroids)if(z!=s && jobs[z]>0 && old.d[z]<=H && newer.d[z]<old.d[z])cout<<s<<'\t'<<z<<'\n';
        }else{
            for(int z:dest[s]){
                if(newer.d[z]>H){cout<<s<<'\t'<<z<<'\t'<<H<<"\t-\n";continue;}
                vector<int> path;
                for(int q=z;q!=s;){
                    int i=newer.previous[q];if(i<0 || E[i].v!=q || path.size()>=E.size())return 5;
                    path.push_back(i);q=E[i].u;
                }
                reverse(path.begin(),path.end());cout<<s<<'\t'<<z<<'\t'<<newer.d[z]<<'\t';
                for(size_t i=0;i<path.size();i++){if(i)cout<<',';cout<<path[i];}cout<<'\n';
            }
        }
    }
    return cout.good()?0:6;
}
