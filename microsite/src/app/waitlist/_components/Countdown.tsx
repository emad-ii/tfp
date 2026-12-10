"use client";

import { useEffect, useState } from "react";

const TARGET_MS = new Date("2026-08-22T12:00:00Z").getTime();

type TimeLeft = {
  days: number;
  hours: number;
  minutes: number;
  seconds: number;
};

export function Countdown() {
  const [timeLeft, setTimeLeft] = useState<TimeLeft | null>(null);
  const [isClient, setIsClient] = useState(false);

  useEffect(() => {
    setIsClient(true);

    const interval = setInterval(() => {
      const diff = Math.floor((TARGET_MS - Date.now()) / 1000);

      if (diff <= 0) {
        setTimeLeft({ days: 0, hours: 0, minutes: 0, seconds: 0 });
        clearInterval(interval);
      } else {
        setTimeLeft({
          days: Math.floor(diff / (3600 * 24)),
          hours: Math.floor((diff % (3600 * 24)) / 3600),
          minutes: Math.floor((diff % 3600) / 60),
          seconds: diff % 60,
        });
      }
    }, 1000);

    return () => clearInterval(interval);
  }, []);

  if (!isClient || !timeLeft) {
    return (
      <div className="flex gap-4 opacity-50 animate-pulse">
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif">--</div>
          <div className="text-xs font-sans tracking-widest uppercase">Days</div>
        </div>
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif">--</div>
          <div className="text-xs font-sans tracking-widest uppercase">Hrs</div>
        </div>
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif">--</div>
          <div className="text-xs font-sans tracking-widest uppercase">Min</div>
        </div>
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif">--</div>
          <div className="text-xs font-sans tracking-widest uppercase">Sec</div>
        </div>
      </div>
    );
  }

  const isCompleted =
    timeLeft.days === 0 &&
    timeLeft.hours === 0 &&
    timeLeft.minutes === 0 &&
    timeLeft.seconds === 0;

  if (isCompleted) {
    return (
      <div className="py-4 border-y border-shadow/20">
        <p className="font-serif text-xl text-dark-gold">Available Now</p>
      </div>
    );
  }

  return (
    <div>
      <div className="flex gap-6 mb-2">
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif text-ink">{timeLeft.days}</div>
          <div className="text-[10px] font-sans tracking-widest uppercase text-shadow mt-1">Days</div>
        </div>
        <div className="text-3xl font-serif text-silver/50">:</div>
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif text-ink">{timeLeft.hours.toString().padStart(2, "0")}</div>
          <div className="text-[10px] font-sans tracking-widest uppercase text-shadow mt-1">Hrs</div>
        </div>
        <div className="text-3xl font-serif text-silver/50">:</div>
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif text-ink">{timeLeft.minutes.toString().padStart(2, "0")}</div>
          <div className="text-[10px] font-sans tracking-widest uppercase text-shadow mt-1">Min</div>
        </div>
        <div className="text-3xl font-serif text-silver/50">:</div>
        <div className="flex flex-col items-center">
          <div className="text-3xl font-serif text-ink">{timeLeft.seconds.toString().padStart(2, "0")}</div>
          <div className="text-[10px] font-sans tracking-widest uppercase text-shadow mt-1">Sec</div>
        </div>
      </div>
      <p className="text-xs text-shadow font-sans italic mt-4">
        Release time to be confirmed
      </p>
    </div>
  );
}
