#include <iostream>
#include <vector>
#include <algorithm>
int main() {
    const int limit = 20000000;
    std::vector<int> phi(6*limit+1), least(limit+1), greatest(limit+1), count(limit+1);
    std::vector<unsigned char> obstruction(limit+1);
    for (int i=1;i<=6*limit;++i) phi[i]=i;
    for (int p=2;p<=6*limit;++p)
        if (phi[p]==p)
            for(int i=p;i<=6*limit;i+=p) phi[i]-=phi[i]/p;
    for (int x=1;x<=6*limit;++x) {
        int k=phi[x];
        if (k>limit) continue;
        if (!count[k]++) least[k]=x;
        greatest[k]=x;
        if (x%36==0) obstruction[k]|=1;
        if (x%100==0) obstruction[k]|=2;
        if (x%30==0) obstruction[k]|=4;
    }
    int totals[8]={}, gap=0;
    for (int k=1;k<=limit;++k) {
        int u=least[k];
        if(!u || greatest[k]!=2*u) continue;
        auto flags=obstruction[k];
        if (!totals[flags]++) std::cout<<"first "<<int(flags)<<" "<<k<<" "<<u<<" "<<count[k]<<"\n";
        if ((flags&1) || ((flags&4) && (u%3 || u%9==0 || (u%5==0 && (flags&2))))) ++gap;
        if (count[k]!=2 && (count[k]%2==0 || (u%5==0 && count[k]%4!=1))) return 1;
    }
    for (int i=0;i<8;++i) std::cout<<"mask "<<i<<" "<<totals[i]<<"\n";
    std::cout<<"remaining "<<gap<<"\n";
}
