import type { ReactNode } from "react";

export function TfpProofNote({ children }: { children?: ReactNode }) {
  return (
    <aside aria-labelledby="tfp-proof-heading" className="mt-8 rounded-sm border border-current/15 bg-white/40 p-5 text-left sm:p-7">
      <p className="text-[11px] font-semibold uppercase tracking-[0.15em]">
        10 December 2026
      </p>
      <h3 id="tfp-proof-heading" className="mt-2 text-xl font-semibold sm:text-2xl">
        What Lean checks
      </h3>
      <p className="mt-3 text-base leading-relaxed">
        Lean 4 checks the paper’s ten listed mathematical results under their
        stated premises, with zero Lean axiom dependencies. The paper and book
        present the philosophical arguments separately.
      </p>
      <p className="mt-3 text-base leading-relaxed">
        The reader notebook works through the fair-coin example. To replay
        the Lean checks, use the verification notebook and source archive.
      </p>
      <div className="mt-4 flex flex-wrap items-center gap-3">
        <a
          href="https://github.com/emad-ii/tfp/blob/main/docs/VERIFY.md"
          className="text-sm font-semibold underline underline-offset-4"
        >
          Read the verification note
        </a>
        <a
          href="https://github.com/emad-ii/tfp/tree/main/proof"
          className="text-sm font-semibold underline underline-offset-4"
        >
          Lean source on GitHub
        </a>
        <a href="https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/read-intelligent-epistemology.ipynb"
          className="inline-flex min-h-11 items-center rounded-sm border border-current/30 px-3 text-sm font-semibold hover:border-current focus-visible:outline-2 focus-visible:outline-offset-2">
          Coin example in Colab
        </a>
        <a href="https://colab.research.google.com/github/emad-ii/tfp/blob/main/notebooks/verify-the-cascade.ipynb" className="text-sm font-semibold underline underline-offset-4">Replay Lean in Colab</a>
        <a href="https://github.com/emad-ii/tfp/blob/main/manuscript/Intelligent%20Epistemology.pdf" className="text-sm font-semibold underline underline-offset-4">Paper PDF on GitHub</a>
        <a href="https://raw.githubusercontent.com/emad-ii/tfp/main/notebooks/read-intelligent-epistemology.ipynb" className="text-sm font-semibold underline underline-offset-4">Download the reader notebook</a>
        <a href="https://raw.githubusercontent.com/emad-ii/tfp/main/notebooks/verify-the-cascade.ipynb" className="text-sm font-semibold underline underline-offset-4">Download the verification notebook</a>
        <a href="https://raw.githubusercontent.com/emad-ii/tfp/main/notebooks/artifacts/finite-cascade-source.zip" className="text-sm font-semibold underline underline-offset-4">Download Lean source (ZIP)</a>
        <a href="https://github.com/emad-ii/tfp/blob/main/docs/release.json" className="text-sm font-semibold underline underline-offset-4">Check the file hashes</a>
        {children}
      </div>
    </aside>
  );
}
