import type { NextConfig } from "next";

const nextConfig: NextConfig = {
  output: "export",
  images: {
    unoptimized: true,
  },
  trailingSlash: true,
  // Pin the workspace root to this app. Multiple lockfiles exist up the tree
  // (the dataroom Next app), and Turbopack would otherwise infer an ancestor
  // as root and try to compile that app's middleware.ts.
  turbopack: {
    root: __dirname,
  },
};

export default nextConfig;
