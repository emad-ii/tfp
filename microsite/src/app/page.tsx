"use client";

import Image from "next/image";
import { TfpProofNote } from "@/components/tfp/TfpProofNote";
import { BOOKS } from "@/content/books";
import { DeckCarousel } from "./_components/DeckCarousel";
import { FeedbackForm } from "./_components/FeedbackForm";
import { MailingListForm } from "./_components/MailingListForm";

export default function Page() {
  const book = BOOKS[0];
  const [lede, ...rest] = book.blurb;

  return (
    <main className="parchment-grain min-h-screen">
      {/* Top bar */}
      <header className="border-b border-[var(--rule)]">
        <div className="mx-auto flex max-w-[1060px] items-center justify-between gap-4 px-6 py-5">
          <div className="flex items-center gap-3">
            <Image
              src="/brand/tfp-logo.png"
              alt="The First Principle"
              width={40}
              height={40}
              priority
              className="h-9 w-9 logo-glow"
            />
            <div className="leading-tight">
              <div className="heading text-[15px] text-[var(--ink)]">
                The <span className="italic" style={{ color: "var(--dark-gold)" }}>First</span> Principle
              </div>
              <div className="caps mt-0.5 text-[9px]">A Reading Preview</div>
            </div>
          </div>
          <div className="flex items-center gap-5">
            <a
              href="#mailing-list"
              className="btn btn-gold !px-4 !py-2 !text-[10px]"
            >
              Join Mailing List
            </a>
          </div>
        </div>
      </header>

      {/* Hero */}
      <section className="border-b border-[var(--rule)]">
        <div className="mx-auto max-w-[1060px] px-6 py-20 md:py-28">
          <div className="grid items-start gap-14 md:grid-cols-[minmax(0,260px)_1fr] md:gap-20">
            <div className="relative mx-auto w-full max-w-[260px] md:mx-0">
              <div
                className="absolute inset-0 translate-x-2 translate-y-2 rounded-[2px]"
                style={{ background: "var(--gold-gradient)", opacity: 0.35 }}
                aria-hidden
              />
              <div className="relative overflow-hidden border border-[var(--ink)]/70 bg-[var(--parchment-hi)] shadow-[0_30px_70px_-30px_rgba(0,0,0,0.45)]">
                <Image
                  src={book.coverPath}
                  alt={`${book.title} cover`}
                  width={520}
                  height={780}
                  priority
                  className="h-auto w-full"
                />
              </div>
            </div>

            <div>
              <div className="caps text-[10px]">
                {book.status ?? "Reading Preview"}
              </div>

              <h1 className="display mt-6 text-[44px] text-[var(--ink)] md:text-[76px]">
                The <span className="gold">First</span>
                <br className="hidden md:block" />
                <span className="md:hidden"> </span>
                Principle
              </h1>

              {book.subtitle && (
                <p className="heading mt-6 max-w-xl text-[17px] italic leading-snug text-[var(--text-soft)] md:text-[20px]">
                  {book.subtitle}
                </p>
              )}

              <div className="mt-8 flex flex-wrap items-center gap-x-4 gap-y-1 text-[11px] uppercase tracking-[0.2em] text-[var(--text-soft)]">
                <span>By {book.author}</span>
                <span style={{ color: "var(--dark-gold)" }}>✦</span>
                <span>PDF &amp; EPUB</span>
              </div>

              <div className="mt-10 flex flex-wrap items-center gap-3">
                <a
                  href={book.pdfPath}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="btn btn-primary"
                >
                  Read PDF
                  <svg width="12" height="12" viewBox="0 0 12 12" aria-hidden>
                    <path
                      d="M2 6h8m0 0L7 3m3 3L7 9"
                      stroke="currentColor"
                      strokeWidth="1.5"
                      fill="none"
                    />
                  </svg>
                </a>
                <a href={book.epubPath} className="btn btn-ghost">
                  Download EPUB
                </a>
                <a href="#paper" className="btn btn-ghost">
                  Paper &amp; Lean
                </a>
                <a href="#feedback" className="btn btn-ghost">
                  Share Feedback
                </a>
              </div>
            </div>
          </div>
        </div>
      </section>

      {/* The trilemma hook → Intelligent Epistemology */}
      <section id="trilemma" className="scroll-mt-20 border-b border-[var(--rule)]">
        <div className="mx-auto max-w-[1060px] px-6 py-20 md:py-24">
          <div className="flex flex-col items-center text-center">
            <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
              The Münchhausen trilemma
            </div>
            <div className="ornament mt-4 w-48" aria-hidden>
              <span style={{ fontSize: "14px" }}>✦</span>
            </div>
            <h2 className="display mt-8 text-[32px] text-[var(--ink)] md:text-[44px]">
              Turtles all the way <span className="gold">down</span>
            </h2>
            <p className="heading mt-5 max-w-2xl text-[16px] italic text-[var(--text-soft)]">
              Give a reason for a belief and someone can ask for a reason for that, too.
              Where does the questioning stop?
            </p>
          </div>

          {/* The three horns of the Münchhausen Trilemma */}
          <div className="mt-14 grid gap-4 md:grid-cols-3">
            {[
              {
                n: "I",
                name: "Infinite Regress",
                line: "Each reason needs a further reason, and that one another, without end.",
              },
              {
                n: "II",
                name: "Circularity",
                line: "A reason depends, in the end, on the belief it was meant to justify.",
              },
              {
                n: "III",
                name: "Dogmatism",
                line: "You take a starting point as given.",
              },
            ].map((horn) => (
              <div key={horn.name} className="card p-7 text-center">
                <div
                  className="mono text-[11px]"
                  style={{ color: "var(--dark-gold)", letterSpacing: "0.2em" }}
                >
                  {horn.n}
                </div>
                <div className="heading mt-3 text-[19px] text-[var(--ink)]">
                  {horn.name}
                </div>
                <p className="mt-3 text-[13.5px] leading-relaxed text-[var(--text-soft)]">
                  {horn.line}
                </p>
              </div>
            ))}
          </div>

          {/* The inference example */}
          <div className="mt-4 flex flex-col items-center">
            <div
              className="caps text-[10px]"
              style={{ color: "var(--text-soft)" }}
              aria-hidden
            >
              Where the book begins
            </div>
            <div className="card card-gold-top mt-4 w-full max-w-[720px] p-8 text-center">
              <div
                className="caps text-[10px]"
                style={{ color: "var(--dark-gold)" }}
              >
                MU · Epistemic Zero
              </div>
              <p className="heading mt-3 text-[21px] text-[var(--ink)] md:text-[24px]">
                <span style={{ color: "var(--dark-gold)" }}>
                  Consistent inference is possible.
                </span>
              </p>
              <p className="mt-4 text-[14px] leading-relaxed text-[var(--text-soft)]">
                A consistent premise entails itself. Starting with that example,
                the book asks what any conclusion owes to the grounds it follows from.
              </p>
            </div>
          </div>

          {/* Bridge to the paper + explainer */}
          <div id="paper" className="mx-auto mt-16 max-w-[680px] scroll-mt-20 text-center">
            <p className="prose-brand text-[16px]">
              The companion paper,{" "}
              <strong style={{ color: "var(--dark-gold)" }}>
                Intelligent Epistemology
              </strong>{" "}
              works through the mathematics. If two explanations predict the same observations,
              those observations leave both explanations open.
            </p>
            <div className="mt-8 flex flex-wrap items-center justify-center gap-3">
              <a
                href="https://epistemology.ii.inc"
                target="_blank"
                rel="noopener noreferrer"
                className="btn btn-primary"
              >
                Open the interactive explainer
                <svg width="12" height="12" viewBox="0 0 12 12" aria-hidden>
                  <path
                    d="M2 6h8m0 0L7 3m3 3L7 9"
                    stroke="currentColor"
                    strokeWidth="1.5"
                    fill="none"
                  />
                </svg>
              </a>
              <a
                href="https://github.com/emad-ii/tfp/blob/main/manuscript/Intelligent%20Epistemology.pdf"
                target="_blank"
                rel="noopener noreferrer"
                className="btn btn-ghost"
              >
                Read the paper (PDF)
              </a>
            </div>
            <TfpProofNote>
              <a href="#mailing-list" className="btn btn-ghost mt-4">
                Get the launch announcement
              </a>
            </TfpProofNote>
          </div>
        </div>
      </section>

      {/* Explainer video */}
      <section id="explainer" className="scroll-mt-20 border-b border-[var(--rule)]">
        <div className="mx-auto max-w-[1060px] px-6 py-20 md:py-24">
          <div className="flex flex-col items-center text-center">
            <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
              Watch the explainer
            </div>
            <div className="ornament mt-4 w-48" aria-hidden>
              <span style={{ fontSize: "14px" }}>✦</span>
            </div>
            <h2 className="display mt-8 text-[32px] text-[var(--ink)] md:text-[44px]">
              Reasoning in the <span className="gold">Intelligence Age</span>
            </h2>
            <p className="heading mt-5 max-w-xl text-[16px] italic text-[var(--text-soft)]">
              A short introduction to the book.
            </p>
          </div>
          <div className="relative mx-auto mt-12 w-full max-w-[880px]">
            <div
              className="absolute inset-0 translate-x-2 translate-y-2 rounded-[2px]"
              style={{ background: "var(--gold-gradient)", opacity: 0.35 }}
              aria-hidden
            />
            <div className="relative overflow-hidden border border-[var(--ink)]/70 bg-[var(--parchment-hi)] shadow-[0_30px_70px_-30px_rgba(0,0,0,0.45)]">
              <video
                controls
                preload="metadata"
                poster={book.coverPath}
                className="block aspect-video h-auto w-full bg-black"
              >
                <source
                  src="https://webstatics.ii.inc/videos/the-first-principle-explainer.mp4"
                  type="video/mp4"
                />
                This browser can’t play the video.
              </video>
            </div>
          </div>
        </div>
      </section>

      {/* Slide deck */}
      <section id="deck" className="scroll-mt-20 border-b border-[var(--rule)]">
        <div className="mx-auto max-w-[1060px] px-6 py-20 md:py-24">
          <div className="flex flex-col items-center text-center">
            <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
              The deck
            </div>
            <div className="ornament mt-4 w-48" aria-hidden>
              <span style={{ fontSize: "14px" }}>✦</span>
            </div>
            <h2 className="display mt-8 text-[32px] text-[var(--ink)] md:text-[44px]">
              Twenty <span className="gold">slides</span>
            </h2>
            <p className="heading mt-5 max-w-xl text-[16px] italic text-[var(--text-soft)]">
              Use the arrow buttons or the left and right arrow keys.
            </p>
          </div>
          <div className="mt-12">
            <DeckCarousel slideCount={20} basePath="/deck" />
          </div>
          <div className="mt-8 flex flex-wrap items-center justify-center gap-3">
            <a
              href="/deck/first-principle-slides.pdf"
              download="The First Principle - Presentation.pdf"
              className="btn btn-primary"
            >
              Download slides (PDF)
              <svg width="12" height="12" viewBox="0 0 12 12" aria-hidden>
                <path
                  d="M2 6h8m0 0L7 3m3 3L7 9"
                  stroke="currentColor"
                  strokeWidth="1.5"
                  fill="none"
                />
              </svg>
            </a>
          </div>
        </div>
      </section>

      {/* About the book */}
      <section className="border-b border-[var(--rule)]">
        <div className="mx-auto max-w-[820px] px-6 py-24">
          <div className="flex flex-col items-center text-center">
            <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
              About the book
            </div>
            <div className="ornament mt-4 w-48" aria-hidden>
              <span style={{ fontSize: "14px" }}>✦</span>
            </div>
          </div>

          <div className="prose-brand mt-12 text-[16.5px]">
            <p className="lede">{lede}</p>
            {rest.map((p, i) => (
              <p key={i}>
                {p.includes("MU (Minimum Update)") ? (
                  <>
                    {p.split("MU (Minimum Update)")[0]}
                    <strong style={{ color: "var(--dark-gold)" }}>
                      MU (Minimum Update)
                    </strong>
                    {p.split("MU (Minimum Update)")[1]}
                  </>
                ) : (
                  p
                )}
              </p>
            ))}
          </div>
        </div>
      </section>

      {/* Mailing list */}
      <section id="mailing-list" className="scroll-mt-20 border-b border-[var(--rule)]">
        <div className="mx-auto max-w-[760px] px-6 py-24">
          <div className="flex flex-col items-center text-center">
            <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
              Mailing List
            </div>
            <div className="ornament mt-4 w-48" aria-hidden>
              <span style={{ fontSize: "14px" }}>✦</span>
            </div>
            <h2 className="display mt-8 text-[32px] text-[var(--ink)] md:text-[44px]">
              Stay in <span className="gold">touch</span>
            </h2>
            <p className="heading mt-5 max-w-lg text-[16px] italic text-[var(--text-soft)]">
              Sign up for new chapters and revisions.
            </p>
          </div>
          <MailingListForm />
        </div>
      </section>

      {/* Feedback */}
      <section id="feedback" className="scroll-mt-20 border-b border-[var(--rule)]">
        <div className="mx-auto max-w-[760px] px-6 py-24">
          <div className="flex flex-col items-center text-center">
            <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
              Reader Feedback
            </div>
            <div className="ornament mt-4 w-48" aria-hidden>
              <span style={{ fontSize: "14px" }}>✦</span>
            </div>
            <h2 className="display mt-8 text-[32px] text-[var(--ink)] md:text-[44px]">
              Questions and <span className="gold">corrections</span>
            </h2>
            <p className="heading mt-5 max-w-lg text-[16px] italic text-[var(--text-soft)]">
              If a passage seems unclear or a claim seems wrong, tell us which one.
            </p>
          </div>
          <FeedbackForm />
        </div>
      </section>

      {/* Closing call */}
      <section>
        <div className="mx-auto max-w-[760px] px-6 py-20 text-center">
          <Image
            src="/brand/tfp-logo.png"
            alt=""
            width={56}
            height={56}
            className="mx-auto h-12 w-12 opacity-90 logo-glow"
          />
          <p
            className="heading mt-6 text-[18px] italic md:text-[22px]"
            style={{ color: "var(--shadow)" }}
          >
            Assume nothing beyond what constraints demand.
          </p>
        </div>
      </section>

      <footer style={{ background: "var(--ink)" }}>
        <div className="mx-auto max-w-[1060px] px-6 py-10">
          <div className="flex flex-wrap items-center justify-between gap-4 text-[11px] text-[var(--silver)]">
            <div className="caps" style={{ color: "var(--pale-gold)" }}>
              Intelligent Internet
            </div>
            <div>
              The First Principle · {book.author} · 2026
            </div>
            <div className="text-[var(--silver)]/70">Free to read online.</div>
          </div>
        </div>
      </footer>
    </main>
  );
}
