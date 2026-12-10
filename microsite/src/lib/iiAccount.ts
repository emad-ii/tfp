export interface IIIdentity {
  id: string;
  traits?: {
    email?: string;
    name?: {
      first?: string;
      last?: string;
    };
    [key: string]: unknown;
  };
  [key: string]: unknown;
}

export const ACCOUNT_BASE_URL = "https://account.ii.inc/web";
export const WHOAMI_URL = `${ACCOUNT_BASE_URL}/api/kratos/sessions/whoami`;

export async function fetchWhoami(): Promise<IIIdentity | null> {
  try {
    const res = await fetch(WHOAMI_URL, { credentials: "include" });
    if (!res.ok) return null;
    const data = (await res.json()) as { identity?: IIIdentity };
    return data.identity ?? null;
  } catch {
    return null;
  }
}

export function redirectToLogin(returnTo: string) {
  const url = new URL(`${ACCOUNT_BASE_URL}/login`);
  url.searchParams.set("return_to", returnTo);
  url.searchParams.set("action", "join_waitlist");
  window.location.href = url.toString();
}
