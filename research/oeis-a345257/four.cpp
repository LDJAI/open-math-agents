#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

// Accumulators for the signed payoff. x and 15-x have opposite signs.
// The score has denominator 5*16^2; the conjectured signed bound is 2/5.
using Matrix = std::array<std::array<int,4>,8>;
constexpr std::array<int,16> words{1,2,4,8,14,13,11,7,3,12,5,10,6,9,0,15};
int slack[17][4][4]{};
int assigned[16]{};
bool symmetry = true;
std::uint64_t nodes = 0, pruned = 0, leaves = 0;
int sign(int word,int i) { return ((word >> i) & 1)*2-1; }

// With two decisions in a complementary pair we may optimize each remaining
// observed word independently in this pair, relaxing consistency between pairs.
int bound(const Matrix& z,int depth,int passes) {
    int total = 0, left = 16-depth;
    for(int x=0;x<8;++x) {
        int ub = 4*(passes+left);
        for(int j=0;j<4;++j) {
            ub=std::max(ub,5*std::abs(z[x][j])+2*passes+5*left);
            for(int k=0;k<4;++k)
                ub=std::max(ub,5*(z[x][j]-z[x][k]+slack[depth][j][k]));
        }
        total+=ub;
    }
    return total;
}

void search(const Matrix& z,int depth,int passes,int used) {
    ++nodes;
    if(bound(z,depth,passes)<=512) {++pruned;return;}
    if(depth==16) {
        ++leaves;
        std::cout<<"strict improvement: ";
        for (int y=0;y<16;++y) std::cout<<assigned[y]<<" ";
        std::cout<<std::endl;
        std::exit(2);
    }
    int y=words[depth];
    for(int a=0;a<=4;++a) {
        // Independent permutations of Alice's observed and output coordinates
        // allow the four singleton input words to be sorted by their actions.
        // Relabel the used output coordinates in order of first appearance.
        if(symmetry && depth>0 && depth<4 && a<assigned[words[depth-1]]) continue;
        if(symmetry && a<4 && a>used) continue;
        assigned[y]=a;
        if(a==4) {search(z,depth+1,passes+1,used);continue;}
        Matrix next=z;
        for(int x=0;x<8;++x) for(int j=0;j<4;++j)
            next[x][j]+=sign(x,a)*sign(y,j);
        search(next,depth+1,passes,std::max(used,a+1));
    }
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--no-symmetry") symmetry = false;
    for(int d=15;d>=0;--d) for(int j=0;j<4;++j) for(int k=0;k<4;++k)
        slack[d][j][k]=slack[d+1][j][k]+std::abs(sign(words[d],j)-sign(words[d],k));
    search(Matrix{},0,0,0);
    std::cout<<"bound 512/1280 on signed payoff; nodes "<<nodes<<" pruned "<<pruned
             <<" improving leaves "<<leaves<<"\n";
}
