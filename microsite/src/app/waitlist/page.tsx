"use client";

import Image from "next/image";
import Link from "next/link";
import { useRouter } from "next/navigation";
import { useEffect, useState } from "react";
import { BOOKS, FIRST_PRINCIPLE_AMAZON_URL } from "@/content/books";
import { fetchWhoami, redirectToLogin, type IIIdentity } from "@/lib/iiAccount";
import {
  isWaitlistRegistered,
  markWaitlistRegistered,
  registerWaitlist,
} from "@/lib/waitlistClient";
import { Countdown } from "./_components/Countdown";

const BUTTON_BASE =
  "inline-flex items-center justify-center px-6 py-3 font-sans font-medium transition-colors duration-200 focus:outline-none focus:ring-2 focus:ring-offset-2 focus:ring-dark-gold disabled:opacity-50 disabled:cursor-not-allowed";
const BUTTON_PRIMARY = "bg-ink text-parchment hover:bg-shadow rounded-sm";
const BUTTON_OUTLINE =
  "border border-ink text-ink hover:bg-ink hover:text-parchment rounded-sm";

export default function WaitlistPage() {
  const router = useRouter();
  const book = BOOKS[0];
  const [identity, setIdentity] = useState<IIIdentity | null>(null);
  const [authChecked, setAuthChecked] = useState(false);
  const [busy, setBusy] = useState(false);
  const [error, setError] = useState("");

  useEffect(() => {
    if (isWaitlistRegistered()) {
      router.replace("/waitlist/success");
      return;
    }
    fetchWhoami().then((value) => {
      setIdentity(value);
      setAuthChecked(true);
    });
  }, [router]);

  async function onJoin() {
    if (busy) return;
    setError("");

    if (isWaitlistRegistered()) {
      router.replace("/waitlist/success");
      return;
    }

    const email = identity?.traits?.email;
    if (!email) {
      redirectToLogin(
        `${window.location.origin}${window.location.pathname}`,
      );
      return;
    }

    setBusy(true);
    try {
      await registerWaitlist(email);
      markWaitlistRegistered(email);
      router.replace("/waitlist/success");
    } catch (err) {
      setError(
        err instanceof Error
          ? err.message
          : "Unable to join right now. Please try again.",
      );
      setBusy(false);
    }
  }

  const registered = isWaitlistRegistered();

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

      {/* Landing */}
      <main className="flex-grow flex flex-col">
        <div className="flex-grow flex items-center justify-center py-12 px-6 md:px-12">
          <div className="max-w-6xl w-full grid grid-cols-1 md:grid-cols-2 gap-16 items-center">
            {/* Left Column: Copy & CTA */}
            <div className="order-2 md:order-1 flex flex-col items-center md:items-start text-center md:text-left">
              <h1 className="font-serif text-5xl md:text-6xl lg:text-7xl leading-tight text-ink mb-4">
                {book.title}
              </h1>
              <h2 className="font-sans text-xl md:text-2xl text-dark-gold mb-2 font-light">
                {book.subtitle}
              </h2>
              <p className="font-sans text-sm md:text-base text-shadow uppercase tracking-widest mb-10">
                By {book.author}
              </p>

              <div className="w-12 h-[1px] bg-dark-gold mb-10"></div>

              <p className="font-sans text-shadow/80 leading-relaxed max-w-md mb-10 text-sm">
                {book.blurb[0]}
              </p>

              <div className="mb-10">
                <Countdown />
              </div>

              <div className="flex flex-col sm:flex-row gap-4 w-full sm:w-auto">
                <button
                  type="button"
                  onClick={onJoin}
                  disabled={busy || !authChecked}
                  className={`${BUTTON_BASE} ${BUTTON_PRIMARY} w-full sm:w-auto px-10`}
                >
                  {registered
                    ? "Check your signup"
                    : busy
                      ? "Joining..."
                      : authChecked
                        ? "Join the waitlist"
                        : "Checking..."}
                </button>
                <a
                  href={FIRST_PRINCIPLE_AMAZON_URL}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="w-full sm:w-auto"
                >
                  <span
                    className={`${BUTTON_BASE} ${BUTTON_OUTLINE} w-full`}
                  >
                    Kindle edition on Amazon
                  </span>
                </a>
              </div>

              {error && (
                <div className="mt-6 p-3 border border-red-500/50 bg-red-500/10 text-red-400 text-sm text-center rounded-sm">
                  {error}
                </div>
              )}

              <p className="mt-8 text-xs text-shadow">
                The book will be free to read online.
              </p>
            </div>

            {/* Right Column: Book Cover */}
            <div className="order-1 md:order-2 flex justify-center md:justify-end">
              <div className="relative w-full max-w-md shadow-2xl">
                <div className="absolute inset-0 bg-gold-gradient blur-3xl opacity-20 transform scale-105 rounded-3xl"></div>
                <Image
                  src={book.coverPath}
                  alt="The First Principle Book Cover"
                  width={520}
                  height={780}
                  priority
                  className="relative z-10 w-full h-auto object-cover border border-shadow/10 rounded-sm"
                  style={{
                    boxShadow:
                      "20px 20px 60px rgba(98, 94, 91, 0.15), -20px -20px 60px rgba(244, 242, 237, 0.5)",
                  }}
                />
              </div>
            </div>
          </div>
        </div>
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
