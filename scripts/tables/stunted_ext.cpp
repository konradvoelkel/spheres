// Ext over the Steenrod algebra A at 2, and over A(2), for the sphere S, the stunted projective spectra P_n = RP^oo/RP^(n-1), n0 <= n <= n1,
// and all of them smashed with the Moore spectrum of Z/2 (M and Q<n>): minimal resolutions in Milnor's basis, with the maps
//   S^n -> P_n -> P_(n+1) -> S^(n+1)  (i, g, p),   X -> X/2 -> X  (j, q),   Ext_A -> Ext_A(2)  (res),
// and the products with the classes of S. Read by stunted_projective.py; the file in data/ext was made in three seconds by
//   g++ -O2 -o stunted_ext scripts/tables/stunted_ext.cpp && ./stunted_ext 15 26 24 17 out.txt && gzip -9n out.txt
// Arguments: n0 n1, the last stem above the bottom cell, the last filtration, the output.
// Output, filtration first: "R X" and lines "s number stem" (generators); "M name" and lines "s x s' y": the map takes x to a sum with y;
// "Y X" and lines "a h s x s' y": h x contains y. A leading t in a name: over A(2).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<int> R;
int K,SM,TT;
vector<vector<R>> B; vector<map<R,int>> IX; vector<int> off0; int NB;
struct V{ vector<u64> w; V(){} V(int n):w((n+63)/64,0){} bool get(int i)const{return w[i>>6]>>(i&63)&1;} void flip(int i){w[i>>6]^=1ull<<(i&63);}
 void operator^=(const V&o){for(size_t i=0;i<o.w.size();i++)w[i]^=o.w[i];} int top()const{for(int i=(int)w.size()-1;i>=0;i--)if(w[i])return i*64+63-__builtin_clzll(w[i]);return -1;} bool zero()const{return top()<0;}};
void gen(int rest,int i,R tail){ if(i==0){ if(rest==0){ while(tail.size()&&tail.back()==0)tail.pop_back(); B.back().push_back(tail);} return;} int q=(1<<i)-1; for(int r=rest/q;r>=0;r--){R t2;t2.push_back(r);t2.insert(t2.end(),tail.begin(),tail.end());gen(rest-r*q,i-1,t2);} }
vector<vector<vector<vector<vector<int>>>>> PC; // [da][ia][db][ib] -> list
vector<vector<vector<vector<char>>>> PD;
const vector<int>& mul(int da,int ia,int db,int ib){
 auto&slot=PC[da][ia][db]; if(slot.empty()){slot.resize(B[db].size());PD[da][ia][db].assign(B[db].size(),0);} if(PD[da][ia][db][ib])return slot[ib]; PD[da][ia][db][ib]=1;
 const R&a=B[da][ia];const R&b=B[db][ib]; map<R,int> res; int m=a.size(),n=b.size(); vector<int> cols(b); vector<int> diag(m+n+2,0);
 function<void(int)> rec; function<void(int,int,int)> row;
 rec=[&](int i){ if(i==m){ vector<int> d(diag); for(int j=0;j<n;j++){ if(d[j+1]&cols[j])return; d[j+1]|=cols[j];} R r(d.begin()+1,d.end()); while(r.size()&&r.back()==0)r.pop_back(); res[r]^=1; return;} row(i,0,a[i]); };
 row=[&](int i,int j,int left){ if(j==n){ int k=i+1; if(diag[k]&left)return; diag[k]|=left; rec(i+1); diag[k]&=~left; return;} for(int x=0;x<=min(cols[j],left>>(j+1));x++){ int k=i+j+2; if(x&&(diag[k]&x))continue; diag[k]|=x; cols[j]-=x; row(i,j+1,left-(x<<(j+1))); cols[j]+=x; diag[k]&=~x; } };
 rec(0); for(auto&p:res)if(p.second)slot[ib].push_back(IX[da+db].at(p.first)); return slot[ib]; }
int act(const R&a,int n){ int tot=0; for(int r:a)tot+=r; if(tot>n)return 0; int bits=n-tot; for(int r:a){ if(bits&r)return 0; bits|=r;} return bits==n; }
struct Ech{ map<int,pair<V,V>> p; };
vector<vector<int>> FB[2],IV[2];
struct Res{ int n; bool sph; bool mo=false; int L=0; int bd(int d)const{return FB[L][d].size();} // module cells n..; sph: only bottom cell
 vector<vector<int>> gd; vector<vector<V>> d; vector<vector<Ech>> E; vector<vector<int>> dimc;
 vector<int> offs(int s,int t)const{ vector<int> o; int k=0; for(int g:gd[s]){ o.push_back(k); if(g<=t)k+=bd(t-g); } o.push_back(k); return o; }
 int dim(int s,int t)const{ if(s>=0)return offs(s,t).back(); if(!mo)return (sph?t==0:t>=0)?1:0; return t<0?0:sph?(t==0?1:t==1?2:0):2; }
 bool has(int t)const{return sph?t==0:t>=0;}
 // a = B[da][ia] applied to v in F_s degree t
 void apply(int da,int ia,int s,const V&v,int t,V&out)const{ if(s<0){ if(v.w.empty()||out.w.empty())return; const R&A=B[da][ia]; 
   if((v.w[0]&1)&&has(t)&&has(t+da)&&act(A,n+t))out.flip(0);
   if(mo){ if((v.w[0]&2)&&t>=1&&has(t-1)&&has(t-1+da)&&act(A,n+t-1))out.flip(1);
     if((v.w[0]&1)&&has(t)&&A.size()&&A[0]>0){ R A2=A; A2[0]--; while(A2.size()&&A2.back()==0)A2.pop_back(); if(has(t+da-1)&&act(A2,n+t))out.flip(1);} } return;} auto o=offs(s,t),o2=offs(s,t+da); for(size_t g=0;g<gd[s].size();g++){ int gg=gd[s][g]; if(gg>t)break; for(int i=o[g];i<o[g+1];i++)if(v.get(i))for(int c:mul(da,ia,t-gg,FB[L][t-gg][i-o[g]])){int q=IV[L][t-gg+da][c]; if(q<0){fprintf(stderr,"not closed\n");exit(1);} out.flip(o2[g]+q);}} }
 void build(){ gd.assign(SM+2,{});d.assign(SM+2,{});E.assign(SM+2,vector<Ech>(TT+1)); 
  for(int t=0;t<=TT;t++){ vector<V> need; for(int b=0;b<2;b++)if(b==0?has(t):(mo&&t>=1&&has(t-1))){V z(2);z.flip(b);need.push_back(z);} 
   for(int s=0;s<=SM+1;s++){ if(t-s>K+1){ // stems beyond range: not needed; 
      need.clear(); continue; }
    if(s>0&&t-(s-1)>K+1){need.clear();}
    int N=dim(s,t), M=dim(s-1,t); vector<V> ker; Ech&e=E[s][t]; int extra=need.size(); int idx=0;
    for(size_t g=0;g<gd[s].size();g++){int gg=gd[s][g]; for(int a:FB[L][t-gg]){ V r(max(M,s==0?2:M)),c(N+extra); c.flip(idx++); apply(t-gg,a,s-1,d[s][g],gg,r); int h; while((h=r.top())>=0){auto it=e.p.find(h); if(it==e.p.end())break; r^=it->second.first;c^=it->second.second;} if(h>=0)e.p[h]={r,c}; else ker.push_back(c);} }
    for(V&v:need){ V r=v,c(N+extra); int h; while((h=r.top())>=0){auto it=e.p.find(h); if(it==e.p.end())break; r^=it->second.first;c^=it->second.second;} if(h>=0){ // new generator with d = r (reduced): d(gen)=v so r = v - stuff
       c.flip(N+(int)(gd[s].size())-0 - (int)0 >=0 ? idx : idx); idx++; gd[s].push_back(t); d[s].push_back(v); e.p[h]={r,c}; } }
    int N2=dim(s,t); for(auto&q:e.p)q.second.second.w.resize((N2+63)/64); for(V&k:ker)k.w.resize((N2+63)/64); need=ker; }
  } }
 bool solve(int s,int t,V z,V&y)const{ y=V(dim(s,t)); const Ech&e=E[s][t]; int h; while((h=z.top())>=0){auto it=e.p.find(h); if(it==e.p.end())return false; z^=it->second.first;y^=it->second.second;} return true; }
};
// chain map f: src F_i -> dst F_{i-j}, internal degree shift: f(g in degree t) in degree t+sh ; values on generators
struct CM{ const Res*a,*b; int j,sh; vector<vector<V>> val; 
 V ap(int i,const V&v,int t)const{ int tt=t+sh; V out(b->dim(i-j,tt)); if(tt<0)return out; auto o=a->offs(i,t); auto o2=b->offs(i-j,tt); for(size_t g=0;g<a->gd[i].size();g++){int gg=a->gd[i][g]; if(gg>t)break; const V&w=val[i][g]; if(gg+sh<0||w.w.empty())continue; bool any=!w.zero(); if(!any)continue; for(int x=o[g];x<o[g+1];x++)if(v.get(x))b->apply(t-gg,FB[a->L][t-gg][x-o[g]],i-j,w,gg+sh,out);} return out; }
 // needs val[start] given; extend
 void extend(int start,int smax){ for(int i=start+1;i<=smax;i++){ val[i].clear(); for(size_t g=0;g<a->gd[i].size();g++){ int t=a->gd[i][g]; if(t-i>K+1||t+sh<0||t+sh-(i-j)>K+(sh<=0)){val[i].push_back(V(max(0,b->dim(i-j,max(0,t+sh)))));continue;} V z=ap(i-1,a->d[i][g],t); V y; if(!b->solve(i-j,t+sh,z,y)){fprintf(stderr,"no lift i=%d t=%d\n",i,t);exit(1);} val[i].push_back(y);} } }
};
FILE*out;
void prmap(const char*name,const CM&c,int smax){ // Ext is dual to the resolution: the class of h goes to the sum of the g with h in the value on g
 fprintf(out,"M %s\n",name); for(int i=max(0,c.j);i<=smax;i++)for(size_t g=0;g<c.a->gd[i].size();g++){ int t=c.a->gd[i][g],tt=t+c.sh; if(tt<0||t-i>K||tt-(i-c.j)>K+1)continue; auto o=c.b->offs(i-c.j,tt); for(size_t h=0;h<c.b->gd[i-c.j].size();h++)if(c.b->gd[i-c.j][h]==tt&&c.val[i][g].get(o[h]))fprintf(out,"%d %zu %d %zu\n",i-c.j,h,i,g);} }

// chain map over a map of cohomology given by phi(t,bit)->bits in degree t+sh of the target module; a: source resolution
typedef function<int(int,int)> Phi;
CM lift(const Res&a,const Res&b,int sh,Phi phi){ CM f; f.a=&a;f.b=&b;f.j=0;f.sh=sh;f.val.assign(SM+2,{});
 for(size_t g=0;g<a.gd[0].size();g++){int t=a.gd[0][g]; if(t+sh>K+1||t+sh<0){f.val[0].push_back(V(max(0,b.dim(0,max(0,t+sh)))));continue;} int im=0; for(int q=0;q<2;q++)if(a.d[0][g].w[0]>>q&1)im^=phi(t,q); V z(2); z.w[0]=im; V y; if(!b.solve(0,t+sh,z,y)){fprintf(stderr,"aug0\n");exit(1);} f.val[0].push_back(y);} f.extend(0,SM); return f; }
CM conn(const Res&c,const Res&mid,const Res&b){ // 0 -> H*b -> H*mid -> H*c -> 0, b shifted by one cell: degree t of mid = degree t-1 of b ; c has one generator
 CM q; q.a=&c;q.b=&b;q.j=1;q.sh=-1;q.val.assign(SM+2,{}); for(size_t g=0;g<c.gd[1].size();g++){int t=c.gd[1][g]; V z(2); auto o=c.offs(0,t); V u(2);u.flip(0); for(int a=0;a<(int)FB[c.L][t].size();a++)if(c.d[1][g].get(a))mid.apply(t,FB[c.L][t][a],-1,u,0,z); if(t-1>K){q.val[1].push_back(V(b.dim(0,t-1)));continue;} V y; if(!b.solve(0,t-1,z,y)){fprintf(stderr,"con t=%d\n",t);exit(1);} q.val[1].push_back(y);} q.extend(1,SM); return q; }
int main(int c,char**v){ int n0=atoi(v[1]),n1=atoi(v[2]); K=atoi(v[3]);SM=atoi(v[4]); out=fopen(v[5],"w"); const int lev=2; TT=K+SM+2;
 for(int d=0;d<=TT;d++){B.push_back({});int i=0;while((1<<(i+1))-1<=d)i++; gen(d,i,{}); IX.push_back({}); for(size_t k=0;k<B[d].size();k++)IX[d][B[d][k]]=k;
  for(int l=0;l<2;l++){FB[l].push_back({});IV[l].push_back(vector<int>(B[d].size(),-1)); for(size_t k=0;k<B[d].size();k++){bool ok=true; if(l)for(size_t z=0;z<B[d][k].size();z++){int cap=(int)z<=lev?(1<<(lev+1-z))-1:0; if(B[d][k][z]>cap)ok=false;} if(ok){IV[l][d][k]=FB[l][d].size();FB[l][d].push_back(k);} } } }
 PC.resize(TT+1);PD.resize(TT+1); for(int d=0;d<=TT;d++){PC[d].resize(B[d].size());PD[d].resize(B[d].size());for(auto&x:PC[d])x.resize(TT+1);for(auto&x:PD[d])x.resize(TT+1);}
 auto mk=[&](int n,bool sph,bool mo,int L){auto r=make_unique<Res>();r->n=n;r->sph=sph;r->mo=mo;r->L=L;r->build();return r;};
 auto pr=[&](const Res&P,string nm){fprintf(out,"R %s\n",nm.c_str()); for(int s=0;s<=SM;s++)for(size_t g=0;g<P.gd[s].size();g++)if(P.gd[s][g]-s<=K)fprintf(out,"%d %zu %d\n",s,g,P.gd[s][g]-s);};
 vector<unique_ptr<Res>> keep; // the resolutions over A, for the restriction to A(2)
 for(int L=0;L<2;L++){ string T=L?"t":""; auto S=mk(0,true,false,L),M=mk(0,true,true,L); size_t at=0;
 auto show=[&](unique_ptr<Res>&P,string a){ pr(*P,T+a); if(L){ prmap(("res "+a).c_str(),lift(*P,*keep[at++],0,[](int,int){return 1;}),SM);} };
 auto prods=[&](const Res&P,string nm){ fprintf(out,"Y %s\n",nm.c_str());
   for(int s=0;s<=SM;s++)for(size_t x=0;x<P.gd[s].size();x++){ int t=P.gd[s][x]; if(t-s>K)continue; CM f; f.a=&P;f.b=S.get();f.j=s;f.sh=-t; f.val.assign(SM+2,{}); for(size_t g=0;g<P.gd[s].size();g++){int tt=P.gd[s][g]-t; V w(tt<0?0:S->dim(0,tt)); if(g==x)w.flip(0); f.val[s].push_back(w);} int top=min(SM,s+(L?1:9)); f.extend(s,top);
     for(int i=s+1;i<=top;i++)for(size_t g=0;g<P.gd[i].size();g++){int tt=P.gd[i][g]-t; if(tt<0||P.gd[i][g]-i>K||tt-(i-s)>K+1)continue; auto o=S->offs(i-s,tt); for(size_t h=0;h<S->gd[i-s].size();h++)if(S->gd[i-s][h]==tt&&f.val[i][g].get(o[h]))fprintf(out,"%d %zu %d %zu %d %zu\n",i-s,h,s,x,i,g);} } };
 auto J=[&](const Res&X,const Res&Q,string nm){ prmap((T+"j "+nm).c_str(),lift(Q,X,0,[](int,int b){return b==0?1:0;}),SM); prmap((T+"q "+nm).c_str(),lift(X,Q,1,[](int,int){return 2;}),SM); };
 show(S,"S");pr(*M,T+"M"); prods(*S,T+"S"); J(*S,*M,"S"); prods(*M,T+"M"); unique_ptr<Res> pp,pq;
 for(int n=n0;n<=n1;n++){ auto P=mk(n,false,false,L),Q=mk(n,false,true,L); string a=to_string(n),z=to_string(n-1); show(P,a);pr(*Q,T+"Q"+a); prods(*P,T+a); prods(*Q,T+"Q"+a); J(*P,*Q,a);
   prmap((T+"i "+a).c_str(),lift(*P,*S,0,[](int t,int){return t==0?1:0;}),SM);
   prmap((T+"iQ "+a).c_str(),lift(*Q,*M,0,[](int t,int b){return t==0?1:(t==1&&b==1)?2:0;}),SM);
   if(pp){ prmap((T+"g "+z).c_str(),lift(*P,*pp,1,[](int,int){return 1;}),SM); prmap((T+"p "+a).c_str(),conn(*S,*pp,*P),SM);
     prmap((T+"gQ "+z).c_str(),lift(*Q,*pq,1,[](int,int b){return 1<<b;}),SM); prmap((T+"pQ "+a).c_str(),conn(*M,*pq,*Q),SM);}
   if(!L)keep.push_back(nullptr); if(pp&&!L)keep[keep.size()-2]=move(pp); pp=move(P);pq=move(Q); if(!L&&n==n1)keep.back()=move(pp); fprintf(stderr,"%d ",n);}
 if(!L)keep.insert(keep.begin(),move(S)); }
}
