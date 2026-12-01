pub fn incrementBytes(dst: []u8) usize {
    var i: usize = 0;
    while (i < dst.len) {
        dst[i] = dst[i] +% 1;
        i = i + 1;
    }
    return i;
}
