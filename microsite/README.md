# The First Principle microsite

This is a standalone source mirror of the [TFP microsite](https://tfp.ii.inc/). Its design, public assets, carousel, and release downloads are preserved here. The microsites repository remains the source for production changes.

- Public launch source: [ii-microsites PR #423](https://github.com/Intelligent-Internet/ii-microsites/pull/423), deployed commit 4984aa3945a2fb064841557c6e83f3ff17dafdfd.
- Pre-launch production snapshot: commit 110db2cc9c3ecd59c5d26a2158dc08a74cc9cfee.
- [Read or download the slide presentation](../presentation/README.md).

Run `npm ci` then `npm run build` using Node 22 or later. Serve the generated `out/` directory with a static server. The example Wrangler config has a placeholder database binding; use your own service configuration for any form deployment. The mirror contains no live database credentials, environment files, or submissions. The site layout is a pinned snapshot; live navigation and production configuration can change independently. The proof box links to the [current zero-axiom Lean verification](../docs/VERIFY.md). Files in `public/papers/` are retained for historical replay and do not describe the current proof.

The book PDF, EPUB, and video are linked to their existing public URLs; they are hosted separately from this source mirror.
