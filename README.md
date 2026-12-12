# One Night in Paris — Anas & Salma

A self-contained static 3D romantic game, inspired by the provided video. Eight chapters, an airplane game, walkable Paris streets, café choices, a real photo gallery, love lock, final question and fireworks. The characters are stylized low-poly models, not exact facial reconstructions.

## Play
Extract the ZIP completely. Open `index.html` in Chrome or Edge. No npm installation is needed. Use arrow keys or WASD; mobile players can use the on-screen arrows. If WebGL is disabled, the software 3D renderer is used, which may be slower or have visual sorting artifacts. For best graphics enable hardware acceleration. Use the Ordinary button for the YouTube player; playback requires internet and is subject to YouTube embedding restrictions. The linked YouTube page is a fallback.

## GitHub Pages
Create a public repository named `our-paris-date`, without adding a README. Open a terminal in the extracted folder containing index.html. Run:

```
git init
git add .
git commit -m "One night in Paris"
git branch -M main
git remote add origin https://github.com/YOUR-USERNAME/our-paris-date.git
git push -u origin main
```

In GitHub repository Settings > Pages select Deploy from a branch > main > / (root) > Save. The address will be https://YOUR-USERNAME.github.io/our-paris-date/ .

The photos and personal details will be publicly accessible, so obtain both partners' agreement before publishing. The noindex tag is not access control.

## Files
- index.html: structure and controls
- style.css: layout and responsive styles
- game.js: procedural 3D renderer, scenes, movement, story logic
- assets/: personal photos

The project has no external game-engine dependency. The music uses an external YouTube embed, not a copied song file.
