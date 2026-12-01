pub fn countNonzero(src: []const u8) usize {
    var i: usize = 0;
    var k: usize = 0;
    while (i < src.len) {
        const b = src[i];
        if (b != 0) {
            k = k + 1;
        }
        i = i + 1;
    }
    return k;
}
