## Gralha Tar — how close can Bend get to C?

I've been working on **Gralha Tar**, a tar archiver written in Bend, alongside a matching implementation in C.

Both versions support creating, listing and extracting `.tar` and `.tar.gz` archives. DEFLATE compression, decompression, Huffman coding and CRC-32 are implemented from scratch in their respective languages, without external compression libraries.

I wanted to explore three things:

- How practical is Bend for real-world systems programming?
- How close can we get to handwritten C performance?
- Can we formally prove correctness properties of an archiver?

### Performance

Creating a gzip archive from 202 MiB of Silesia data at compression level 6.

```text
Tool              1 worker  10 workers  Speedup
Bend 2.0.40          3.57s       0.83s    4.32×
C                    2.07s       0.48s    4.33×
Bend 2.0.40 fast     3.57s       0.75s    4.77×
C fast               1.95s       0.41s    4.75×
Bend dev             2.67s       0.63s    4.20×
Bend dev fast        2.73s       0.58s    4.68×
GNU tar + pigz       4.33s       0.81s    5.37×
GNU tar + gzip       4.24s           —        —
bsdtar               4.26s           —        —
```

Medians of five runs on Apple Silicon. Dev uses the experimental `opt/integration` compiler branch. Fast builds enable parallel checksums and Clang -O3.

All six Bend and C builds produced **byte-for-byte identical archives**, regardless of worker count.

There's still room to improve memory consumption and extraction speed.

### Formal verification

The Bend implementation separates the pure archive logic from filesystem effects. This allows the same core to run against a model filesystem during proof checking.

All **12 laws** passed Bend's proof checker, covering properties including archive round trips, listings, extraction path safety and corruption handling.

The proofs cover the default Bend core under documented assumptions. Native I/O, the C twin and the optional parallel checksum path are outside their scope.

### Try it yourself

https://github.com/nicolas-abril/gralha-tar

With `bend2-libs` checked out alongside the repository:

```sh
bend tar.bend -o tar
./tar -czf demo.tgz README.md LICENSE
./tar -tzf demo.tgz
```

I'd love feedback, particularly from people running Linux or machines with more cores. I'm curious how well Bend scales on different hardware!
