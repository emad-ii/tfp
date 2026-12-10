"use client";

import Image from "next/image";
import { useCallback, useEffect, useState } from "react";

type DeckCarouselProps = {
  slideCount: number;
  basePath: string;
};

function slideSrc(basePath: string, oneBasedIndex: number) {
  return `${basePath}/slide-${String(oneBasedIndex).padStart(2, "0")}.jpg`;
}

export function DeckCarousel({ slideCount, basePath }: DeckCarouselProps) {
  const [index, setIndex] = useState(0);

  const goPrev = useCallback(() => {
    setIndex((i) => (i - 1 + slideCount) % slideCount);
  }, [slideCount]);

  const goNext = useCallback(() => {
    setIndex((i) => (i + 1) % slideCount);
  }, [slideCount]);

  useEffect(() => {
    function onKey(event: KeyboardEvent) {
      if (event.key === "ArrowLeft") {
        goPrev();
      } else if (event.key === "ArrowRight") {
        goNext();
      }
    }
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [goPrev, goNext]);

  const currentSlide = index + 1;

  return (
    <div className="flex flex-col items-center">
      <div className="relative w-full max-w-[960px]">
        <div className="relative mx-auto aspect-video w-full overflow-hidden bg-[var(--parchment-hi)] shadow-[0_40px_80px_-40px_rgba(0,0,0,0.55)]">
          <Image
            key={currentSlide}
            src={slideSrc(basePath, currentSlide)}
            alt={`Slide ${currentSlide} of ${slideCount}`}
            width={1920}
            height={1080}
            priority={currentSlide === 1}
            className="h-full w-full object-contain"
          />
        </div>

        <button
          type="button"
          onClick={goPrev}
          aria-label="Previous slide"
          className="absolute left-2 top-1/2 -translate-y-1/2 flex h-11 w-11 items-center justify-center rounded-full bg-[var(--parchment-hi)]/90 text-[var(--ink)] shadow-[0_10px_30px_-10px_rgba(0,0,0,0.4)] backdrop-blur transition hover:bg-[var(--parchment-hi)] hover:text-[var(--dark-gold)] md:-left-6"
        >
          <svg width="16" height="16" viewBox="0 0 16 16" aria-hidden>
            <path
              d="M10 3L5 8l5 5"
              stroke="currentColor"
              strokeWidth="1.5"
              fill="none"
              strokeLinecap="round"
              strokeLinejoin="round"
            />
          </svg>
        </button>

        <button
          type="button"
          onClick={goNext}
          aria-label="Next slide"
          className="absolute right-2 top-1/2 -translate-y-1/2 flex h-11 w-11 items-center justify-center rounded-full bg-[var(--parchment-hi)]/90 text-[var(--ink)] shadow-[0_10px_30px_-10px_rgba(0,0,0,0.4)] backdrop-blur transition hover:bg-[var(--parchment-hi)] hover:text-[var(--dark-gold)] md:-right-6"
        >
          <svg width="16" height="16" viewBox="0 0 16 16" aria-hidden>
            <path
              d="M6 3l5 5-5 5"
              stroke="currentColor"
              strokeWidth="1.5"
              fill="none"
              strokeLinecap="round"
              strokeLinejoin="round"
            />
          </svg>
        </button>
      </div>

      <div
        className="caps mt-6 text-[10px] tabular-nums"
        style={{ color: "var(--text-soft)" }}
      >
        Slide {currentSlide} / {slideCount}
      </div>
    </div>
  );
}
