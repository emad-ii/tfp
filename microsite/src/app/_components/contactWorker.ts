"use client";

export type ContactFormKey = "tfp-feedback" | "tfp-mailing-list";

export const CONTACT_WORKER_URL = process.env.NEXT_PUBLIC_CONTACT_WORKER_URL ?? "";
export const TURNSTILE_SITE_KEY = process.env.NEXT_PUBLIC_TURNSTILE_SITE_KEY ?? "";

export async function submitContactForm(payload: {
  form: ContactFormKey;
  name: string;
  email: string;
  message: string;
  turnstileToken: string;
  company_url: string;
}) {
  if (!CONTACT_WORKER_URL) {
    throw new Error("Contact form endpoint is not configured.");
  }

  const res = await fetch(CONTACT_WORKER_URL, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify(payload),
  });
  const data = (await res.json().catch(() => ({}))) as { error?: string };

  if (!res.ok) {
    throw new Error(data.error || "Unable to submit right now.");
  }
}
