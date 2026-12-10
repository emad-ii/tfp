const REGISTERED_KEY = "tfp_waitlist_registered";
const EMAIL_KEY = "tfp_waitlist_email";

export function isWaitlistRegistered() {
  if (typeof window === "undefined") return false;
  return window.localStorage.getItem(REGISTERED_KEY) === "1";
}

export function waitlistEmail() {
  if (typeof window === "undefined") return null;
  return window.localStorage.getItem(EMAIL_KEY);
}

export function markWaitlistRegistered(email: string) {
  if (typeof window === "undefined") return;
  window.localStorage.setItem(REGISTERED_KEY, "1");
  window.localStorage.setItem(EMAIL_KEY, email);
}

export async function registerWaitlist(email: string) {
  const res = await fetch("/api/waitlist", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ email }),
  });
  const data = (await res.json().catch(() => ({}))) as { error?: string };
  if (!res.ok) {
    throw new Error(data.error || "Unable to join the waitlist right now.");
  }
}
