# C01: raccord du modèle de matrice au jeu à une clé honnête

**Verdict : `MATRIX_COUPLING_CONDITIONAL_FIXED_TAIL_OPEN`.** Le modèle à
512 candidats et le générateur sans plafond du moteur coïncident **sur les
sorties API** pour toutes les opérations du challenger sur une clé honnête si ses 36 préfixes
ont déjà fourni 256 coefficients acceptés. Dans le jeu classique complet,
ce remplacement paie un seul événement par clé, soit au plus
`2 epsilon_A,fixed` dans la convention d'avantage à deux mondes.

Le [raisonnement](PROOF.md) rend explicite la définition exacte de
`epsilon_A,fixed` et la question de terminaison. Le lecteur
[`verify.py`](verify.py) épingle la source actuelle, `engine_poly.rs`,
`Cargo.toml`, `Cargo.lock`, la spécification et
le corpus synthétique R1 archivé. Il recalcule `rho=KG(d)[0:32]`, vérifie
son placement dans la clé publique, parcourt les 36 flux SHAKE128 de
chacune des 1 000 clés archivées et compare `A[0,0]` à l'encodage
enregistré par l'ancien binaire Rust. Les trois contrôles de frontière
portent sur un succès immédiat, un succès au dernier candidat et un
échec au plafond.

Résultat retenu : 1 000 clés, 36 000 flux, aucun échec au plafond dans
ce corpus ; le maximum observé est 294 candidats. Les 1 000 lignes
`A[0,0]` et les 1 000 expansions `rho` concordent. Les graines sont des
fixtures synthétiques archivées ; leur absence d'échec ne fournit pas
une probabilité de population ni une assurance cryptographique. Le
corpus provient d'une image Rust historique ; la source actuelle est
liée par empreinte et ancres, sans nouvelle preuve d'équivalence binaire
ou d'égalité des temps, de la mémoire et des autres traces de ressources.

Le contrôle arithmétique indépendant pour des flux idéaux uniformes
situe la borne par union entre `2^-540` et `2^-539`. Ce résultat ne
quantifie pas `epsilon_A,fixed` pour SHA3/SHAKE fixées. Le moteur et les
formats R1 sont inchangés ; C01 concret reste ouvert.

Rejeu depuis la racine NIST :

```powershell
python -I -S -B research/reproducibility/c01_matrix_game/verify.py verify
```
