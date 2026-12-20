# Contrôle Rust complémentaire

Commande exécutée le 20 décembre 2026 dans WSL, depuis la racine NIST,
avec la toolchain Linux `1.91.1`, les dépendances hors ligne et
`Cargo.lock` SHA-256
`ad9f28bdd7332407c054eed738e782a81e60f0c5180022e8b173fb2987f70cb3` :

```text
cargo +1.91.1 test -p kem1536 \
  noise_expansion_overwrites_its_owner_and_matches_independent_shake \
  --locked --offline
```

Résultat : le test unitaire ciblé passe (`1 passed`, `0 failed`). Il
compare une sortie de 192 octets de la dérivation `N` à une empreinte
calculée indépendamment avec Python `hashlib`. C'est un vecteur fini
sur la primitive exécutée, distinct de la preuve universelle du
convertisseur pour toute entrée de 192 octets et distinct d'une
hypothèse de sécurité SHAKE.
