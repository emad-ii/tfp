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
        Lean 4 checks 87 numbered results under the paper’s stated hypotheses.
        The proofs use only standard Lean axioms. The book develops the
        philosophical arguments.
      </p>
      <p className="mt-3 text-base leading-relaxed">
        The reader notebook works through the fair-coin example. To replay
        the Lean checks, use the verification notebook and source archive.
      </p>
      <div className="mt-4 flex flex-wrap items-center gap-3">
        <a
          href="/papers/intelligent-epistemology-2026-12-10-verification.txt"
          className="text-sm font-semibold underline underline-offset-4"
        >
          Read the verification note
        </a>
        <a
          href="https://github.com/emad-ii/tfp/tree/2026-12-10"
          className="text-sm font-semibold underline underline-offset-4"
        >
          Lean source on GitHub
        </a>
        <a href="https://colab.research.google.com/github/emad-ii/tfp/blob/2026-12-10/notebooks/read-intelligent-epistemology.ipynb"
          className="inline-flex min-h-11 items-center rounded-sm border border-current/30 px-3 text-sm font-semibold hover:border-current focus-visible:outline-2 focus-visible:outline-offset-2">
          Open in Colab
        </a>
        <a href="https://colab.research.google.com/github/emad-ii/tfp/blob/2026-12-10/notebooks/verify-intelligent-epistemology.ipynb" className="text-sm font-semibold underline underline-offset-4">Replay Lean in Colab</a>
        <a href="https://github.com/emad-ii/tfp/blob/2026-12-10/manuscript/Intelligent%20Epistemology.pdf" className="text-sm font-semibold underline underline-offset-4">Paper PDF on GitHub</a>
        <a href="/papers/intelligent-epistemology-2026-12-10-read.ipynb" className="text-sm font-semibold underline underline-offset-4">Download the reader notebook</a>
        <a href="/papers/intelligent-epistemology-2026-12-10-verify.ipynb" className="text-sm font-semibold underline underline-offset-4">Download the verification notebook</a>
        <a href="/papers/intelligent-epistemology-2026-12-10-source.zip" className="text-sm font-semibold underline underline-offset-4">Download the pinned Lean package</a>
        <a href="/papers/intelligent-epistemology-2026-12-10-checksums.txt" className="text-sm font-semibold underline underline-offset-4">Check the file hashes</a>
        {children}
      </div>
    </aside>
  );
}
