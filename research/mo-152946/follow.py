s=open('deep.cpp').read().replace('t<=200000','t<=1000000').replace('if(period)break;', '''if(period)break;
   if(t%200000==0){
    int best=0,q=0,v2=0;
    for(auto [p,e]:a){if(e>best)best=e,q=p;if(p==2)v2=e;}
    cout<<"t "<<t<<" winner "<<q<<" max "<<best<<" v2 "<<v2<<endl;
   }''')
open('follow.cpp','w').write(s)
