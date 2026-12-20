# C01 — raccord fonctionnel du bruit Rust au modèle CBD(3)

20 décembre 2026. Cette capsule ajoute un contrat **universel sur les
octets d'entrée** du convertisseur de bruit R1. Le vérificateur épingle
par SHA-256 les sources Rust de `noise_into`, de la réduction modulaire
et les sources EasyCrypt du sampler, de l'anneau et du calendrier PKE.
Il énumère 262 144 vues locales de deux octets, couvrant toutes les
positions et toutes les valeurs possibles des 192 octets lus par
`noise_into`. Le résultat lie, pour chaque coefficient, la valeur
canonique écrite par le Rust transcrit à `cbd3_canonical` du modèle.
La preuve de couverture et les limites sont dans [PROOF.md](PROOF.md).

Le même contrôle vérifie les 12 adresses `(graine, nonce)` de la
génération des clés et les 13 de l'encapsulation, les boucles de rang
six et l'encodage source du rôle `N`. Il conserve le cas de réemploi
des sorties lorsque les deux graines sont égales. Un test Rust ciblé
du dépôt compare déjà un exemple de sortie SHAKE-256 à un oracle Python
indépendant ; ce vecteur fini complète le contrôle de conversion sans
en changer la portée universelle sur **les octets reçus**.

Cette capsule ne prouve ni la loi pseudo-aléatoire du SHAKE fixé,
ni l'équivalence sémantique complète entre Rust et EasyCrypt,
ni celle du binaire, ni un avantage IND-CCA. Le raccord de fonctions
abstraites `noise_poly` à la primitive SHAKE exécutée reste une
obligation cryptographique distincte. **C01 concret reste ouvert.**

Rejeu public depuis la racine du dépôt :
`python -I -S -B research/reproducibility/c01_rust_noise/check.py`.
Le test Rust ciblé se rejoue avec
`cargo test -p kem1536 noise_expansion_overwrites_its_owner_and_matches_independent_shake`.
