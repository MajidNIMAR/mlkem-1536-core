# Raccord du bruit Rust au modèle CBD(3)

Le [rapport](REPORT.md), la [preuve de couverture](PROOF.md) et le
[test Rust ciblé](RUST_TEST.md) décrivent
un contrôle universel de la conversion de chaque bloc de 192 octets
en 256 coefficients CBD(3), pour les sources Rust et EasyCrypt épinglées.
Le contrôle examine les 262 144 vues locales possibles et le calendrier
des 25 nonces R1.

Depuis la racine du dépôt :

```sh
python3 -I -S -B research/reproducibility/c01_rust_noise/check.py
```

Ce résultat porte sur la conversion source et les octets fournis à la
fonction. Il ne prouve ni la distribution de SHAKE fixé, ni la
sémantique du binaire, ni C01 concret.
