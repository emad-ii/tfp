"use client";

import { useState, type FormEvent } from "react";
import { TurnstileField } from "./TurnstileField";
import {
  submitContactForm,
  TURNSTILE_SITE_KEY,
} from "./contactWorker";

type Status = "idle" | "submitting" | "ok" | "error";

const EMAIL_RE = /^[^\s@]+@[^\s@]+\.[^\s@]+$/;
const MAX_LEN = 5000;

export function FeedbackForm() {
  const [name, setName] = useState("");
  const [email, setEmail] = useState("");
  const [message, setBody] = useState("");
  const [honeypot, setHoneypot] = useState("");
  const [turnstileToken, setTurnstileToken] = useState("");
  const [turnstileResetKey, setTurnstileResetKey] = useState(0);
  const [status, setStatus] = useState<Status>("idle");
  const [info, setInfo] = useState<string | null>(null);

  async function onSubmit(e: FormEvent<HTMLFormElement>) {
    e.preventDefault();
    setStatus("submitting");
    setInfo(null);

    const trimmedMessage = message.trim();
    const trimmedEmail = email.trim();
    if (!trimmedMessage) {
      setStatus("error");
      setInfo("Please share your thoughts before sending.");
      return;
    }
    if (trimmedMessage.length > MAX_LEN) {
      setStatus("error");
      setInfo(`Please keep feedback under ${MAX_LEN} characters.`);
      return;
    }
    if (trimmedEmail && !EMAIL_RE.test(trimmedEmail)) {
      setStatus("error");
      setInfo("Please enter a valid email address.");
      return;
    }
    if (!TURNSTILE_SITE_KEY || !turnstileToken) {
      setStatus("error");
      setInfo("Please complete the verification before sending.");
      return;
    }

    try {
      await submitContactForm({
        form: "tfp-feedback",
        name: name.trim(),
        email: trimmedEmail,
        message: trimmedMessage,
        turnstileToken,
        company_url: honeypot,
      });
      setStatus("ok");
      setInfo("Feedback received. Thank you for reading.");
      setHoneypot("");
    } catch (error) {
      setStatus("error");
      setInfo(error instanceof Error ? error.message : "Unable to submit right now.");
    } finally {
      setTurnstileResetKey((key) => key + 1);
    }
  }

  if (status === "ok") {
    return (
      <div className="mt-10 border border-[var(--rule-strong)] bg-[var(--parchment-hi)] px-5 py-6 text-center shadow-[0_20px_50px_-35px_rgba(0,0,0,0.35)]">
        <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
          Feedback Sent
        </div>
        <p className="heading mt-3 text-[17px] italic text-[var(--ink)]">
          Thank you for reading and sharing your thoughts.
        </p>
        <p className="mt-3 text-[13px] leading-relaxed text-[var(--text-soft)]">
          Your feedback has been received. We will review it carefully.
        </p>
      </div>
    );
  }

  return (
    <form onSubmit={onSubmit} className="mt-10 flex flex-col gap-3">
      <div className="grid gap-3 md:grid-cols-2">
        <input
          type="text"
          placeholder="Your name (optional)"
          value={name}
          onChange={(e) => setName(e.target.value)}
          className="border border-[var(--rule-strong)] bg-[var(--parchment-hi)] px-4 py-3 text-[14px] text-[var(--ink)] placeholder:text-[var(--text-dim)] focus:border-[var(--dark-gold)] focus:outline-none"
          autoComplete="name"
          disabled={status === "submitting"}
        />
        <input
          type="email"
          placeholder="Email (optional)"
          value={email}
          onChange={(e) => setEmail(e.target.value)}
          className="border border-[var(--rule-strong)] bg-[var(--parchment-hi)] px-4 py-3 text-[14px] text-[var(--ink)] placeholder:text-[var(--text-dim)] focus:border-[var(--dark-gold)] focus:outline-none"
          autoComplete="email"
          disabled={status === "submitting"}
        />
      </div>
      <textarea
        required
        placeholder="What stayed with you? What would you sharpen?"
        value={message}
        onChange={(e) => setBody(e.target.value)}
        rows={6}
        className="border border-[var(--rule-strong)] bg-[var(--parchment-hi)] px-4 py-3 text-[14px] leading-relaxed text-[var(--ink)] placeholder:text-[var(--text-dim)] focus:border-[var(--dark-gold)] focus:outline-none"
        disabled={status === "submitting"}
      />
      <input
        type="text"
        name="company_url"
        value={honeypot}
        onChange={(e) => setHoneypot(e.target.value)}
        className="hidden"
        tabIndex={-1}
        autoComplete="off"
        aria-hidden="true"
      />
      {TURNSTILE_SITE_KEY ? (
        <TurnstileField
          siteKey={TURNSTILE_SITE_KEY}
          resetKey={turnstileResetKey}
          onToken={setTurnstileToken}
        />
      ) : (
        <div className="text-[12px] text-[#a23b3b]">
          Verification is not configured.
        </div>
      )}
      <div className="flex flex-wrap items-center gap-4">
        <button
          type="submit"
          disabled={
            status === "submitting" ||
            message.trim().length === 0 ||
            !turnstileToken
          }
          className="btn btn-primary disabled:cursor-not-allowed disabled:opacity-60"
        >
          {status === "submitting" ? "Sending..." : "Send Feedback"}
        </button>
        {info && (
          <span
            className="text-[12px]"
            style={{
              color:
                status === "error" ? "#a23b3b" : "var(--text-soft)",
            }}
          >
            {info}
          </span>
        )}
      </div>
    </form>
  );
}
