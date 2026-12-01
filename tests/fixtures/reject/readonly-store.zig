fn f(src: []const u8) u8 {
    src[0] = 1;
    return src[0];
}
