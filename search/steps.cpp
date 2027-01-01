// Looks for forced relations between events "a*2^t is nonzero in some table", using:
//   J(a*b)(J a s) = J a (J b s),  entries grow along exponents,  and 1*16 => 1*32 => 1*64 => 1*128 (known).
// Two formulas count as equal only when their braids agree (Burau matrices at a random point mod 2^61-1).
// For each event X it assumes X never happens and lists what else then never happens.
// This is a search, not a proof. "Not forced" only means these rules do not settle it.
//   g++ -O3 -march=native -std=c++20 steps.cpp -o steps && ./steps 18 40 5000 1600 50
//   arguments: table order, largest integer, number of formulas, how many to multiply, matrix size
#include <bits/stdc++.h>
using namespace std; typedef uint32_t u; typedef uint64_t U; typedef unsigned __int128 W;
const U P=(1ull<<61)-1; U mul(U a,U b){W z=(W)a*b; U r=(U)(z&P)+(U)(z>>61); return r>=P?r-P:r;} U ad(U a,U b){U r=a+b;return r>=P?r-P:r;} U sb(U a,U b){return a>=b?a-b:a+P-b;}
U pw(U a,U e){U r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
int M,D; u N; vector<uint64_t> off; vector<u> len_,d; U T,Ti;
u op(u a,u b){return a==N?b:d[off[a]+(b-1)%len_[a]];}
typedef vector<U> V;
struct El{u val;int n;V A,I;string name;}; vector<El> E;
V app(const V&X,const V&v){V r(D);for(int i=0;i<D;i++){W s=0;for(int j=0;j<D;j++){if(X[i*D+j]&&v[j]){s+=mul(X[i*D+j],v[j]);}}r[i]=(U)(s%P);}return r;}
V appsh(const V&X,const V&v){V w(D,0);for(int i=1;i<D;i++)w[i-1]=v[i];V r=app(X,w),o(D);o[0]=v[0];for(int i=1;i<D;i++)o[i]=r[i-1];return o;} // last strand must be unused
V s1(const V&v){V r=v;r[0]=ad(mul(sb(1,T),v[0]),mul(T,v[1]));r[1]=v[0];return r;}
V s1i(const V&v){V r=v;r[0]=v[1];r[1]=ad(mul(Ti,v[0]),mul(sb(1,Ti),v[1]));return r;}
V act(const El&a,const El&b,const V&v){return app(a.A,appsh(b.A,s1(appsh(a.I,v))));}
V acti(const El&a,const El&b,const V&v){return appsh(a.A,s1i(appsh(b.I,app(a.I,v))));}
int main(int c,char**v){ M=atoi(v[1]);int K=atoi(v[2]),cap=atoi(v[3]),L=atoi(v[4]);D=atoi(v[5]);N=1u<<M;mt19937_64 R(7);T=R()%P;Ti=pw(T,P-2);
 off.resize(N+1);len_.resize(N+1);for(u a=N-1;a;a--){off[a]=d.size();u x=a+1;d.push_back(x);u l=1;while(x!=N){x=d[off[x]+a%len_[x]];d.push_back(x);l++;}len_[a]=l;}
 V rv(D);for(auto&x:rv)x=R()%P; map<pair<U,U>,int> id; V h1(D),h2(D);for(int i=0;i<D;i++)h1[i]=R()%P,h2[i]=R()%P; auto key=[&](const V&x){U a=0,b=0;for(int i=0;i<D;i++)a=ad(a,mul(h1[i],x[i])),b=ad(b,mul(h2[i],x[i]));return make_pair(a,b);};
 V Id(D*D,0);for(int i=0;i<D;i++)Id[i*D+i]=1; E.push_back({1,1,Id,Id,"1"}); id[key(rv)]=0;
 long coll=0;
 auto find=[&](int i,int j){auto it=id.find(key(act(E[i],E[j],rv)));if(it==id.end())return -1;if(E[it->second].val!=op(E[i].val,E[j].val))coll++;return it->second;};
 auto add=[&](int i,int j){int n=max(E[i].n,E[j].n)+1;if(n>D-1)return -1;int f=find(i,j);if(f>=0)return f;if((int)E.size()>=cap)return -1;
   El e;e.val=op(E[i].val,E[j].val);e.n=n;e.A.assign(D*D,0);e.I=e.A;for(int k=0;k<D;k++){V b(D,0);b[k]=1;V x=act(E[i],E[j],b),y=acti(E[i],E[j],b);for(int r=0;r<D;r++){e.A[r*D+k]=x[r];e.I[r*D+k]=y[r];}}
   e.name=j==0&&all_of(E[i].name.begin(),E[i].name.end(),::isdigit)?to_string(stoi(E[i].name)+1):"("+E[i].name+"*"+E[j].name+")"; id[key(app(e.A,rv))]=E.size();E.push_back(e);return (int)E.size()-1;};
 for(int k=1;k<K;k++)add(k-1,0);
 int B=add(add(add(12,13),11),6);
 for(int s=1;s<cap&&(int)E.size()<cap;s++)for(int j=0;j<=s&&s<(int)E.size();j++){add(s,j);add(j,s);}
 int n=E.size(); vector<array<signed char,32>>J(n);for(int i=0;i<n;i++)for(int t=0;t<M;t++)J[i][t]=__builtin_ctz(op(E[i].val,1u<<t));
 set<u> dv;for(auto&e:E)dv.insert(e.val); 

 L=min(L,n); struct Pr{int i,j,e;}; vector<Pr> pr; for(int i=0;i<L;i++)for(int j=0;j<L;j++){if(max(E[i].n,E[j].n)+1>D-1)continue;int e=find(i,j);if(e>=0)pr.push_back({i,j,e});}
 map<pair<int,int>,int> PT; for(auto&p:pr)PT[{p.i,p.j}]=p.e;
 printf("A_%d: %d terms, %zu products, key clashes %ld\n",M,n,pr.size(),coll);
 // b+1 is b*1
 vector<int> suc(n,-1); for(auto&p:pr) if(p.j==0) suc[p.i]=p.e;
 auto nd=[&](int e,int t){return e*M+t;};
 vector<pair<string,int>>ev={{"q5",nd(0,4)},{"row11",nd(10,4)},{"row13",nd(12,16)},{"d64",nd(B,6)}};
 auto test=[&](int X,string xn)->vector<char>{
  vector<int> uf(n);iota(uf.begin(),uf.end(),0); function<int(int)> fi=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};
  long merges=0,bad=0; auto un=[&](int a,int b){a=fi(a);b=fi(b);if(a==b)return false;if(E[a].val!=E[b].val)bad++;if(a>b)swap(a,b);uf[b]=a;merges++;return true;};
  vector<char> inf(n*M,0); inf[X]=1;
  for(int round=1;round<=60;round++){
   // edges over classes
   vector<vector<int>> Rv(n*M); auto edge=[&](int p,int q){if(p!=q)Rv[q].push_back(p);};
   vector<vector<int>> Fw(n*M);
   auto ed=[&](int e,int t,int e2,int t2){int p=nd(fi(e),t),q=nd(fi(e2),t2);if(p!=q){Rv[q].push_back(p);Fw[p].push_back(q);}};
   for(int e=0;e<n;e++)if(fi(e)==e)for(int t=1;t<M;t++)if(J[e][t]==M&&J[e][t-1]==M)ed(e,t,e,t-1);
   for(auto&p:pr){int i=p.i,j=p.j,e=p.e;for(int s=0;s<M;s++){int as=J[i][s],bs=J[j][s];if(as<M){if(J[e][as]!=M)continue;if(bs<M){ed(e,as,i,bs);ed(i,bs,e,as);}else{ed(e,as,j,s);if(J[i][M-1]==M)ed(e,as,i,M-1);}}else if(bs<M&&J[i][bs]==M&&J[e][M-1]==M)ed(i,bs,e,M-1);}}
   for(int t=4;t<7;t++)ed(0,t,0,t+1); // known: 1*16 => 1*32 => 1*64 => 1*128
   vector<char> I2(n*M,0);deque<int>q;for(int x=0;x<n*M;x++)if(inf[x]){int y=nd(fi(x/M),x%M);if(!I2[y]){I2[y]=1;q.push_back(y);}}
   while(q.size()){int x=q.front();q.pop_front();for(int p:Rv[x])if(!I2[p]){I2[p]=1;q.push_back(p);}}
   inf=I2; long ni=count(inf.begin(),inf.end(),1);
   bool ch=false;
   // e*2^t is always 0  =>  e*(b+2^t) = e*b
   for(auto&p:pr){int i=fi(p.i);int t=-1;for(int k=0;k<M;k++)if(inf[nd(i,k)]){t=k;break;}if(t<0||t>5)continue;int b=p.j;for(int k=0;k<(1<<t)&&b>=0;k++)b=suc[b];if(b<0)continue;auto it=PT.find({p.i,b});if(it!=PT.end()&&un(it->second,p.e))ch=true;}
   for(bool c2=true;c2;){c2=false;unordered_map<long long,int>H;for(auto&p:pr){long long k=(long long)fi(p.i)*n+fi(p.j);auto[it,nw]=H.insert({k,p.e});if(!nw&&un(it->second,p.e))c2=ch=true;}}
   if(!ch){ if(bad)puts("MISMATCH"); vector<char> out(n*M);for(int e=0;e<n;e++)for(int t=0;t<M;t++)out[nd(e,t)]=inf[nd(fi(e),t)]; return out; printf("If %s never happens (%d rounds): %ld events can never happen, %ld terms become equal, mismatches %ld\n",xn.c_str(),round,ni,merges,bad);
     for(auto&[t,y]:ev)if(y!=X)printf("    %s: %s\n",t.c_str(),inf[nd(fi(y/M),y%M)]?"CONTRADICTION if it happens, so it would be equivalent":"still possible by these laws");
     int a12=PT.count({0,1})?PT[{0,1}]:-1; printf("    1*2 = 12 forced: %s\n",fi(a12)==fi(11)?"yes":"no");
     string z,o;for(int a=2;a<=min(K,64);a++)for(int t=0;t<7;t++)if(J[a-1][t]==M)(inf[nd(fi(a-1),t)]?z:o)+=" "+to_string(a)+"*"+to_string(1<<t); printf("    never:%s\n    still possible:%s\n",z.c_str(),o.c_str()); break;}
  } return {};};

 // order every board square between row 11 and q(5)
 auto Z=[&](int a,int t){return nd(a-1,t);};
 vector<pair<int,int>> sq={{1,4}}; for(int a=2;a<=min(K,40);a++)for(int t=0;t<7;t++)if(J[a-1][t]==M)sq.push_back({a,t});
 map<pair<int,int>,vector<char>> I; for(auto q:sq)I[q]=test(Z(q.first,q.second),"");
 auto F=[&](pair<int,int>x,pair<int,int>y){return I[y][Z(x.first,x.second)];}; // x happening forces y
 pair<int,int> top={1,4},bot={11,4}; vector<vector<pair<int,int>>> cls;
 for(auto q:sq){ if(!(F(top,q)&&F(q,bot)))continue; bool put=false; for(auto&c:cls)if(F(q,c[0])&&F(c[0],q)){c.push_back(q);put=true;break;} if(!put)cls.push_back({q}); }
 puts("classes from q5 down to row11:"); for(size_t i=0;i<cls.size();i++){printf(" [%zu]",i);for(auto q:cls[i])printf(" %d*%d",q.first,1<<q.second);printf("   forces:");for(size_t j=0;j<cls.size();j++)if(j!=i&&F(cls[i][0],cls[j][0]))printf(" %zu",j);puts("");}
 puts("covering relations (x happening forces y, nothing between):"); int m=cls.size();
 auto R2=[&](int i,int j){return i!=j&&F(cls[i][0],cls[j][0]);};
 for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(R2(i,j)){bool c=true;for(int k=0;k<m;k++)if(R2(i,k)&&R2(k,j))c=false;if(c)printf("   %d*%d => %d*%d\n",cls[i][0].first,1<<cls[i][0].second,cls[j][0].first,1<<cls[j][0].second);}
 auto r13=vector<char>(); int t2=0; for(auto q:sq) if(F(q,top)) t2++; printf("squares forcing q5 (incl. itself): %d of %zu\n",t2,sq.size());
 int eq=0;for(auto q:sq)if(q.first>1&&F(q,top)&&F(top,q))eq++; printf("equivalent to q5: %d squares\n",eq);

}
