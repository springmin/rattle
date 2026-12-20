static const long values[8] = {3, 5, 7, 11, 13, 17, 19, 23};
long sum_array(void) {
    long s = 0;
    for (int i = 0; i < 8; i++) s += values[i];
    return s;
}
