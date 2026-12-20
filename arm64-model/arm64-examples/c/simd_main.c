static int a[8] = {1,2,3,4,5,6,7,8};
static int b[8] = {10,20,30,40,50,60,70,80};
static int d[8];
void add_arrays(int*, const int*, const int*, int);
long sum_arrays(const int*, const int*, int);
long run(void) {
    add_arrays(d, a, b, 8);
    return d[0] + d[7] + sum_arrays(a, b, 8);
}
