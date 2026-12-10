interface Env {
  TFP_WAITLIST_DB: D1Database;
}

const JSON_HEADERS = { "content-type": "application/json; charset=utf-8" };
const EMAIL_RE = /^[^\s@]+@[^\s@]+\.[^\s@]+$/;

function json(status: number, data: unknown) {
  return new Response(JSON.stringify(data), {
    status,
    headers: JSON_HEADERS,
  });
}

async function ensureTable(env: Env) {
  await env.TFP_WAITLIST_DB.prepare(
    `CREATE TABLE IF NOT EXISTS waitlist_entries (
      email TEXT NOT NULL PRIMARY KEY,
      created_at TEXT NOT NULL DEFAULT (strftime('%Y-%m-%dT%H:%M:%fZ', 'now'))
    )`,
  ).run();
}

export async function onRequestPost(context: {
  request: Request;
  env: Env;
}) {
  const { request, env } = context;

  let payload: { email?: unknown };
  try {
    payload = (await request.json()) as { email?: unknown };
  } catch {
    return json(400, { error: "Invalid JSON." });
  }

  const email =
    typeof payload.email === "string"
      ? payload.email.trim().toLowerCase().slice(0, 254)
      : "";

  if (!email || !EMAIL_RE.test(email)) {
    return json(400, { error: "Please enter a valid email address." });
  }

  try {
    await ensureTable(env);
    await env.TFP_WAITLIST_DB.prepare(
      "INSERT OR IGNORE INTO waitlist_entries (email) VALUES (?)",
    )
      .bind(email)
      .run();
  } catch (error) {
    console.error("tfp waitlist insert failed", error);
    return json(502, { error: "Unable to join the waitlist right now." });
  }

  return json(200, { ok: true });
}
