# TFP Public Downloads

The TFP site serves the book PDF and EPUB directly from the public
`webstatics.ii.inc` GCS bucket. The deck continues to use the public R2 Worker
endpoint. None of these files require a password or session cookie.

## Book PDF and EPUB

Use a new versioned object name for each release so clients never receive stale
content from an immutable cache. Upload with the correct response metadata:

```sh
gcloud storage cp /path/to/the-first-principle.pdf \
  gs://webstatics.ii.inc/microsites/tfp/books/the-first-principle-YYYY-MM-DD.pdf \
  --content-type=application/pdf \
  --content-disposition='inline; filename="The First Principle.pdf"' \
  --cache-control='public, max-age=31536000, immutable'

gcloud storage cp /path/to/the-first-principle.epub \
  gs://webstatics.ii.inc/microsites/tfp/books/the-first-principle-YYYY-MM-DD.epub \
  --content-type=application/epub+zip \
  --content-disposition='attachment; filename="The First Principle.epub"' \
  --cache-control='public, max-age=31536000, immutable'
```

Update `src/content/books.ts` to point at the new public URLs. The PDF button is
a normal new-tab link and the EPUB button follows the object's attachment
header, so neither download depends on cross-origin `fetch` access.

## Deck PDF

The public slides are available from `/deck/first-principle-slides.pdf`.
The PDF embeds the same 20 JPEG files used by the carousel, in order.
Verify the download from a signed-out browser and compare the embedded
images after replacing any slide.
