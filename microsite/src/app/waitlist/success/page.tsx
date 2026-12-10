"use client";

import Link from "next/link";
import { useRouter } from "next/navigation";
import { useEffect, useState } from "react";
import { FIRST_PRINCIPLE_AMAZON_URL } from "@/content/books";
import { isWaitlistRegistered, waitlistEmail } from "@/lib/waitlistClient";

const SHARE_URL = "https://tfp.ii.inc/waitlist";
const SHARE_TEXT =
  "I just joined the waitlist for Emad Mostaque's new book, The First Principle.";

const BUTTON_BASE =
  "inline-flex items-center justify-center px-6 py-3 font-sans font-medium transition-colors duration-200 focus:outline-none focus:ring-2 focus:ring-offset-2 focus:ring-dark-gold disabled:opacity-50 disabled:cursor-not-allowed";
const BUTTON_OUTLINE =
  "border border-ink text-ink hover:bg-ink hover:text-parchment rounded-sm";

const SHARE_BUTTON =
  "w-10 h-10 rounded-full border border-shadow/20 flex items-center justify-center text-ink hover:border-dark-gold hover:text-dark-gold transition-colors";

export default function WaitlistSuccessPage() {
  const router = useRouter();
  const [email, setEmail] = useState<string | null>(null);
  const [ready, setReady] = useState(false);

  useEffect(() => {
    if (!isWaitlistRegistered()) {
      router.replace("/waitlist");
      return;
    }
    setEmail(waitlistEmail());
    setReady(true);
  }, [router]);

  const shareUrl = encodeURIComponent(SHARE_URL);
  const shareText = encodeURIComponent(SHARE_TEXT);

  async function copyLink() {
    try {
      await navigator.clipboard.writeText(SHARE_URL);
    } catch {
      // Clipboard may be unavailable; nothing else to do.
    }
  }

  return (
    <div className="flex flex-col min-h-screen">
      {/* Header */}
      <header className="py-8 px-6 md:px-12 flex justify-center border-b border-shadow/10">
        <Link
          href="/"
          className="inline-flex flex-col items-center"
        >
          <span className="font-sans text-xs tracking-[0.2em] uppercase text-ink/70 mb-1">
            The
          </span>
          <span className="font-serif text-3xl text-ink">First Principle</span>
        </Link>
      </header>

      {/* Success */}
      <main className="flex-grow flex flex-col">
        {ready ? (
          <div className="flex-grow flex flex-col items-center justify-center py-12 px-6 relative">
            {/* Decorative background lines */}
            <div className="absolute inset-0 overflow-hidden pointer-events-none opacity-20 flex justify-center items-center">
              <div className="w-[1px] h-full bg-dark-gold absolute left-1/4"></div>
              <div className="w-[1px] h-full bg-dark-gold absolute right-1/4"></div>
              <div className="h-[1px] w-full bg-dark-gold absolute top-1/3"></div>
            </div>

            <div className="relative z-10 text-center max-w-lg w-full">
              {/* Success Icon */}
              <div className="mx-auto w-16 h-16 rounded-full border border-dark-gold flex items-center justify-center mb-8">
                <svg
                  className="w-8 h-8 text-dark-gold"
                  fill="none"
                  stroke="currentColor"
                  viewBox="0 0 24 24"
                >
                  <path
                    strokeLinecap="round"
                    strokeLinejoin="round"
                    strokeWidth={1}
                    d="M5 13l4 4L19 7"
                  />
                </svg>
              </div>

              <h1 className="font-serif text-4xl text-ink mb-6">
                You&rsquo;re on the waitlist
              </h1>

              <p className="font-sans text-shadow text-lg mb-8 leading-relaxed">
                Thanks for signing up.
              </p>

              <div className="w-16 h-[1px] bg-dark-gold/50 mx-auto mb-8"></div>

              <div className="bg-white/40 border border-dark-gold/20 p-6 rounded-sm mb-10">
                <p className="font-sans text-sm text-ink font-medium mb-1">
                  Free to read online at launch
                </p>
                <p className="font-sans text-xs text-shadow">
                  We will notify you at{" "}
                  <span className="font-bold">{email}</span> when it becomes
                  available.
                </p>
              </div>

              <div className="mb-12">
                <a
                  href={FIRST_PRINCIPLE_AMAZON_URL}
                  target="_blank"
                  rel="noopener noreferrer"
                >
                  <span className={`${BUTTON_BASE} ${BUTTON_OUTLINE} px-8`}>
                    Kindle edition on Amazon
                  </span>
                </a>
              </div>

              {/* Sharing */}
              <div className="border-t border-shadow/10 pt-8">
                <p className="font-sans text-xs uppercase tracking-widest text-shadow mb-4">
                  Share the book
                </p>
                <div className="flex justify-center gap-4">
                  <a
                    href={`https://twitter.com/intent/tweet?text=${shareText}&url=${shareUrl}`}
                    target="_blank"
                    rel="noopener noreferrer"
                    className={SHARE_BUTTON}
                    title="Share on X"
                  >
                    <svg viewBox="0 0 24 24" className="w-4 h-4 fill-current">
                      <path d="M18.244 2.25h3.308l-7.227 8.26 8.502 11.24H16.17l-5.214-6.817L4.99 21.75H1.68l7.73-8.835L1.254 2.25H8.08l4.713 6.231zm-1.161 17.52h1.833L7.084 4.126H5.117z" />
                    </svg>
                  </a>
                  <a
                    href={`https://www.linkedin.com/sharing/share-offsite/?url=${shareUrl}`}
                    target="_blank"
                    rel="noopener noreferrer"
                    className={SHARE_BUTTON}
                    title="Share on LinkedIn"
                  >
                    <svg viewBox="0 0 24 24" className="w-4 h-4 fill-current">
                      <path d="M20.447 20.452h-3.554v-5.569c0-1.328-.027-3.037-1.852-3.037-1.853 0-2.136 1.445-2.136 2.939v5.667H9.351V9h3.414v1.561h.046c.477-.9 1.637-1.85 3.37-1.85 3.601 0 4.267 2.37 4.267 5.455v6.286zM5.337 7.433c-1.144 0-2.063-.926-2.063-2.065 0-1.138.92-2.063 2.063-2.063 1.14 0 2.064.925 2.064 2.063 0 1.139-.925 2.065-2.064 2.065zm1.782 13.019H3.555V9h3.564v11.452zM22.225 0H1.771C.792 0 0 .774 0 1.729v20.542C0 23.227.792 24 1.771 24h20.451C23.2 24 24 23.227 24 22.271V1.729C24 .774 23.2 0 22.222 0h.003z" />
                    </svg>
                  </a>
                  <a
                    href={`mailto:?subject=${encodeURIComponent("The First Principle")}&body=${shareText}%20${shareUrl}`}
                    className={SHARE_BUTTON}
                    title="Share via Email"
                  >
                    <svg
                      className="w-5 h-5"
                      fill="none"
                      stroke="currentColor"
                      viewBox="0 0 24 24"
                    >
                      <path
                        strokeLinecap="round"
                        strokeLinejoin="round"
                        strokeWidth={1.5}
                        d="M3 8l7.89 5.26a2 2 0 002.22 0L21 8M5 19h14a2 2 0 002-2V7a2 2 0 00-2-2H5a2 2 0 00-2 2v10a2 2 0 002 2z"
                      />
                    </svg>
                  </a>
                  <button
                    type="button"
                    onClick={copyLink}
                    className={SHARE_BUTTON}
                    title="Copy Link"
                  >
                    <svg
                      className="w-5 h-5"
                      fill="none"
                      stroke="currentColor"
                      viewBox="0 0 24 24"
                    >
                      <path
                        strokeLinecap="round"
                        strokeLinejoin="round"
                        strokeWidth={1.5}
                        d="M13.828 10.172a4 4 0 00-5.656 0l-4 4a4 4 0 105.656 5.656l1.102-1.101m-.758-4.899a4 4 0 005.656 0l4-4a4 4 0 00-5.656-5.656l-1.1 1.1"
                      />
                    </svg>
                  </button>
                </div>
              </div>
            </div>
          </div>
        ) : (
          <div className="flex-grow"></div>
        )}
      </main>

      {/* Footer */}
      <footer className="py-8 px-6 md:px-12 text-center border-t border-shadow/10 mt-auto">
        <p className="font-sans text-xs text-shadow uppercase tracking-widest">
          &copy; {new Date().getFullYear()} Intelligent Internet. All rights
          reserved.
        </p>
      </footer>
    </div>
  );
}
