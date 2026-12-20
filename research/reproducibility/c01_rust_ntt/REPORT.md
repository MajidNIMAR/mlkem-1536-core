# C01 — contrôle universel de la NTT scalaire R1, 20 décembre 2026

**Décision : `NTT_SOURCE_MODEL_BOUND; C01_CONCRETE_OPEN`.** Le lecteur
`verify.py` passe sur le source actuel. Il contrôle les deux matrices
de transformation de 256×256 éléments, la relation d'orthogonalité
des racines et les 65 536 produits de base négacycliques. La [preuve
de portée](PROOF.md) établit pourquoi ces contrôles de base, avec la
linéarité des papillons et le contrat modulaire vérifié dans ce lot,
s'étendent à tous les polynômes canoniques, puis aux sommes de six
produits de la PKE R1. Les chiffres du rejeu figurent dans
[RESULT.json](RESULT.json).

Exécution depuis la racine `NIST` :

```text
python -I -S -B research/reproducibility/c01_rust_ntt/verify.py
```

Le fichier Rust de l'arithmétique, le KEM et la spécification sont
épinglés par SHA-256. La traduction des boucles Rust en Python est
manuelle et explicite. Ce lot vérifie le contrat de `product` et
`reduce_once` sur toutes ses entrées utiles. Le passage au source
suppose aussi les sémantiques ordinaires des indices, boucles et opérations
source. Une contre-lecture de la transcription a été effectuée ; elle
ne remplace pas un interprète formel de Rust.

La borne est fonctionnelle et mathématique. Elle n'établit aucune
équivalence de binaire, d'échantillonnage SHA3/SHAKE, de codecs complets
ou de jeu IND-CCA. Le raccord intégral entre KeyGen/Encaps/Decaps Rust
et le modèle EasyCrypt n'est pas fermé par ce lot. **C01 reste ouvert.**
