#include <algorithm>
#include <cassert>
#include <string>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
constexpr int cap = 90;
Word part[cap+1][cap+1]{}, selfdual[cap+1]{};
constexpr Word point=0xa0761d6478bd642fULL;
struct Layer {
    bool printProfiles;
    const std::vector<Word>& prev;
    std::vector<Word> hash;
    int length[cap+1]{};
    Word offset[cap+1]{};
    Word rank=0;

    void visit(int remain, int maxPart, int depth, Word correction) {
        if (remain==0) {
            Word total=0;
            for (int j=0;j<depth;++j)
                if (length[j]>length[j+1]) {
                    Word index=rank+offset[j];
                    assert(index<prev.size());
                    total+=prev[index];
                }
            hash[rank]=1+point*total;
            if (printProfiles) {
                std::cout << "shape ";
                for (int i=0;i<depth;++i) {
                    if (i) std::cout << ",";
                    std::cout << length[i];
                }
                std::cout << " " << hash[rank] << "\n";
            }
            ++rank;
            return;
        }
        for (int a=1;a<=std::min(remain,maxPart);++a) {
            length[depth]=a;
            length[depth+1]=0;
            // The deleted row shortens the suffix of every earlier row by one.
            // P(r,a-1) counts partitions whose first part is strictly smaller than a.
            Word oldTerm=part[remain][a-1];
            Word newTerm=a==1 ? 0 : part[remain-1][a-2];
            offset[depth]=correction+newTerm-oldTerm;
            visit(remain-a,a,depth+1,correction+part[remain-1][a-1]-oldTerm);
        }
    }
};

int main(int argc,char**argv) {
    int bound=argc>1 ? std::atoi(argv[1]) : 65;
    assert(bound>=1 && bound<=cap);
    for(int a=0;a<=bound;++a)part[0][a]=1;
    for(int n=1;n<=bound;++n)
        for(int a=1;a<=bound;++a)
            part[n][a]=part[n][a-1]+(a<=n ? part[n-a][a] : 0);
    selfdual[0]=1;
    for(int a=1;a<=bound;a+=2)
        for(int n=bound;n>=a;--n)selfdual[n]+=selfdual[n-a];
    std::vector<Word> prev{1};
    for(int n=1;n<=bound;++n) {
        Layer layer{argc>2 && std::string(argv[2])=="--profiles",prev,std::vector<Word>(part[n][n])};
        layer.visit(n,n,0,0);
        assert(layer.rank==layer.hash.size());
        prev.swap(layer.hash);
        std::vector<Word>().swap(layer.hash);
        auto sorted=prev;
        std::sort(sorted.begin(),sorted.end());
        Word unique=std::unique(sorted.begin(),sorted.end())-sorted.begin();
        Word orbits=(prev.size()+selfdual[n])/2;
        std::cout<<n<<" "<<prev.size()<<" "<<selfdual[n]<<" "<<unique<<" "<<orbits<<std::endl;
        if(unique!=orbits)return 2;
    }
}
