"use client";

import { FormEvent, useCallback, useState } from "react";

import { TurnstileField } from "./TurnstileField";

const subscribeWorkerUrl = process.env.NEXT_PUBLIC_GHOST_SUBSCRIBE_WORKER_URL ?? "";
const turnstileSiteKey = process.env.NEXT_PUBLIC_TURNSTILE_SITE_KEY ?? "";

export function MailingListForm() {
  const [status, setStatus] = useState<"idle" | "loading" | "success" | "error">(
    "idle",
  );
  const [error, setError] = useState("");
  const [turnstileToken, setTurnstileToken] = useState("");
  const [turnstileResetKey, setTurnstileResetKey] = useState(0);
  const [consent, setConsent] = useState(false);
  const handleTurnstileToken = useCallback((token: string) => {
    setTurnstileToken(token);
  }, []);

  async function handleSubmit(event: FormEvent<HTMLFormElement>) {
    event.preventDefault();

    const formData = new FormData(event.currentTarget);
    const email = String(formData.get("email") ?? "").trim();
    const name = String(formData.get("name") ?? "").trim();
    const companyUrl = String(formData.get("company_url") ?? "").trim();

    if (!subscribeWorkerUrl) {
      setStatus("error");
      setError("Mailing list endpoint is not configured.");
      return;
    }
    if (!email) {
      setStatus("error");
      setError("Please enter a valid email address.");
      return;
    }
    if (!consent) {
      setStatus("error");
      setError("Please confirm your consent to receive emails.");
      return;
    }
    if (!turnstileToken) {
      setStatus("error");
      setError("Please complete the verification.");
      return;
    }

    setStatus("loading");
    setError("");

    let response: Response;
    try {
      response = await fetch(`${subscribeWorkerUrl.replace(/\/$/, "")}/subscribe`, {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
        },
        body: JSON.stringify({
          source: "tfp",
          name,
          email,
          turnstileToken,
          company_url: companyUrl,
        }),
      });
    } catch {
      setStatus("error");
      setError("There was an error sending the email, please try again.");
      setTurnstileResetKey((value) => value + 1);
      return;
    }

    if (!response.ok) {
      const data = (await response.json().catch(() => ({}))) as { error?: string };
      setStatus("error");
      setError(data.error || "There was an error sending the email, please try again.");
      setTurnstileResetKey((value) => value + 1);
      return;
    }

    setStatus("success");
    event.currentTarget.reset();
    setConsent(false);
  }

  return (
    <form
      onSubmit={handleSubmit}
      className={`ghost-members-form mt-10 flex flex-col gap-3 ${status}`}
    >
      <div className="ghost-form-fields flex flex-col gap-3">
        <div className="grid gap-3 md:grid-cols-2">
          <input
            name="name"
            type="text"
            placeholder="Your name (optional)"
            className="border border-[var(--rule-strong)] bg-[var(--parchment-hi)] px-4 py-3 text-[14px] text-[var(--ink)] placeholder:text-[var(--text-dim)] focus:border-[var(--dark-gold)] focus:outline-none"
            autoComplete="name"
          />
          <input
            name="email"
            type="email"
            required
            placeholder="you@example.com"
            className="border border-[var(--rule-strong)] bg-[var(--parchment-hi)] px-4 py-3 text-[14px] text-[var(--ink)] placeholder:text-[var(--text-dim)] focus:border-[var(--dark-gold)] focus:outline-none"
            autoComplete="email"
          />
        </div>
        <input
          type="text"
          name="company_url"
          tabIndex={-1}
          autoComplete="off"
          className="hidden"
          aria-hidden="true"
        />
        <label className="flex items-start gap-3 text-left text-[13px] leading-relaxed text-[var(--text-soft)]">
          <input
            type="checkbox"
            name="consent"
            checked={consent}
            onChange={(event) => setConsent(event.target.checked)}
            required
            className="mt-1 h-4 w-4 flex-shrink-0 border border-[var(--rule-strong)] accent-[var(--dark-gold)]"
          />
          <span className="text-[var(--ink)]">
            I would like to receive emails about new books, papers, releases,
            and related material from L42 Ltd (trading as Intelligent
            Internet). I understand that I can unsubscribe at any time using
            the link in any email.
          </span>
        </label>
        <p className="text-[12px] leading-relaxed text-[var(--text-dim)]">
          We rely on your consent to send you these communications. You may
          withdraw your consent at any time by clicking the unsubscribe link in
          any email or by contacting us at{" "}
          <a
            href="mailto:privacy@ii.inc"
            className="underline hover:text-[var(--dark-gold)]"
          >
            privacy@ii.inc
          </a>
          . Your personal data will be processed in accordance with our Privacy
          Policy, available{" "}
          <a
            href="https://ii.inc/web/privacy-policy"
            className="underline hover:text-[var(--dark-gold)]"
          >
            here
          </a>
          . L42 Ltd (trading as Intelligent Internet), registered in England
          and Wales, is the data controller.
        </p>
        {turnstileSiteKey && (
          <TurnstileField
            siteKey={turnstileSiteKey}
            resetKey={turnstileResetKey}
            onToken={handleTurnstileToken}
          />
        )}
        <div className="flex flex-wrap items-center gap-4">
          <button
            type="submit"
            disabled={status === "loading" || status === "success"}
            className="btn btn-primary ghost-submit-button"
          >
            <span className="ghost-submit-label">Subscribe</span>
            <span className="ghost-loading-label">Subscribing...</span>
          </button>
          {error && <span className="text-[12px] text-[#a23b3b]">{error}</span>}
        </div>
      </div>
      <div className="ghost-success-panel border border-[var(--rule-strong)] bg-[var(--parchment-hi)] px-5 py-6 text-center shadow-[0_20px_50px_-35px_rgba(0,0,0,0.35)]">
        <div className="caps text-[10px]" style={{ color: "var(--dark-gold)" }}>
          Check your inbox
        </div>
        <p className="heading mt-3 text-[17px] italic text-[var(--ink)]">
          We sent you a confirmation email.
        </p>
        <p className="mt-3 text-[13px] leading-relaxed text-[var(--text-soft)]">
          Click the link in that email to complete your subscription.
        </p>
      </div>
    </form>
  );
}
