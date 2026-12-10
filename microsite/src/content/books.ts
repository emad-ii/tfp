/**
 * Book metadata. Add more books here; each one gets its own `/book/[slug]` page below
 * the public reading page.
 *
 * When adding a book:
 *   1. Drop <slug>.epub into /public/books/
 *   2. Run `python3 scripts/epub_to_pdf.py public/books/<slug>.epub public/books/<slug>.pdf`
 *   3. Copy a cover image (PNG or JPG) to /public/books/<slug>-cover.<ext>
 *   4. Append an entry to BOOKS below.
 */

export interface BookChapter {
  label: string;
  kind: "part" | "chapter" | "frontmatter" | "backmatter";
}

export interface Book {
  id: string;
  title: string;
  subtitle?: string;
  author: string;
  date: string;
  /** Short one-line tagline shown below the title. */
  tagline: string;
  /** Two or three sentences describing the book, shown in the hero. */
  blurb: string[];
  /** Public URL for the PDF. */
  pdfPath: string;
  /** Public URL for the EPUB. */
  epubPath: string;
  /** Path to cover image under /public. */
  coverPath: string;
  /** Rough page count for the PDF. */
  pages?: number;
  /** Table of contents, taken from the book itself. */
  chapters: BookChapter[];
  /** Status or note shown near the hero (e.g. "Draft"). */
  status?: string;
}

export const FIRST_PRINCIPLE_AMAZON_URL = "https://www.amazon.com/dp/B0HTK9Z6PQ";

export const BOOKS: Book[] = [
  {
    id: "first-principle",
    title: "The First Principle",
    subtitle: "What evidence lets us believe",
    author: "Emad Mostaque",
    date: "March 2026",
    tagline: "What makes an answer worth believing?",
    blurb: [
      "What makes an answer worth believing?",
      "Ask for a reason and you can always ask for another. The First Principle starts one step earlier, with the possibility of giving a reason at all. Emad Mostaque calls the rule MU (Minimum Update): assume nothing beyond what the constraints demand.",
      "The book asks what the evidence settles in the Münchhausen trilemma, Hume’s problem of induction, and Gettier’s cases of justified true belief. It asks the same question of answers from AI.",
      "Emad Mostaque is the founder of Intelligent Internet and the founder and former CEO of Stability AI.",
    ],
    pdfPath:
      "https://webstatics.ii.inc/microsites/tfp/books/the-first-principle-2026-09-04.pdf",
    epubPath:
      "https://webstatics.ii.inc/microsites/tfp/books/the-first-principle-2026-09-04.epub",
    coverPath: "/books/first-principle-cover.png",
    status: "Reading preview",
    chapters: [
      { label: "Introduction", kind: "frontmatter" },
      { label: "Part One", kind: "part" },
      { label: "1. The First Crack", kind: "chapter" },
      { label: "2. The Fourth Option", kind: "chapter" },
      { label: "Part Two", kind: "part" },
      { label: "3. Epistemic Zero", kind: "chapter" },
      { label: "4. The Components", kind: "chapter" },
      { label: "5. Self-Grounding", kind: "chapter" },
      { label: "Part Three", kind: "part" },
      { label: "6. Hume's Ghost", kind: "chapter" },
      { label: "7. Hume's Guillotine", kind: "chapter" },
      { label: "8. The New Riddle", kind: "chapter" },
      { label: "9. The Best Explanation", kind: "chapter" },
      { label: "10. The Lottery", kind: "chapter" },
      { label: "11. Do You Really Know?", kind: "chapter" },
      { label: "12. The Skeptic's Self-Defeat", kind: "chapter" },
      { label: "13. Popper's Wager", kind: "chapter" },
      { label: "14. The Epistemic Virtues", kind: "chapter" },
      { label: "Interlude", kind: "frontmatter" },
      { label: "Part Four", kind: "part" },
      { label: "15. Science Derived", kind: "chapter" },
      { label: "16. Thinking Together", kind: "chapter" },
      { label: "17. Machines That Reason", kind: "chapter" },
      { label: "18. The Transition", kind: "chapter" },
      { label: "Epilogue", kind: "backmatter" },
      { label: "Coda", kind: "backmatter" },
      { label: "A Note on the Formal Derivations", kind: "backmatter" },
      { label: "Bibliography", kind: "backmatter" },
    ],
  },
];

export const bookById = (id: string) => BOOKS.find((b) => b.id === id);
