# Rejeu EasyCrypt de l'argument FO typé

Ce lot rejoue la preuve générique FO publiée par [Almeida et al.](https://eprint.iacr.org/2024/843), puis vérifie un adaptateur aux **tailles et types** du profil expérimental R1. Il importe le théorème depuis un second fichier : cette étape détecte notamment une preuve laissée ouverte à la fin d'un clone.

La preuve concerne un jeu classique à dérivation aléatoire. Les opérations PKE R1, SHA3/SHAKE fixés et le programme Rust restent abstraits dans l'adaptateur. Pour les plafonds illustratifs choisis, l'énumération des messages et sa condition de cardinalité sont prouvées. Le théorème conserve des prémisses sur les requêtes de l'adversaire, la terminaison, la correction, l'avantage CPA et le rejet. **Ce lot ne ferme pas C01 concret et ne donne aucun niveau de sécurité à R1.**

## Rejeu

Prévoir WSL Ubuntu 22.04 (ou un environnement Linux compatible), `git`, `curl`, `dpkg-deb`, `python3`, `sha256sum` et PRoot exécutable. Les archives de l'outillage sont téléchargées sous une racine temporaire explicite, puis vérifiées par SHA-256. Aucune installation globale n'est effectuée.

Sur le PC du projet, depuis WSL :

```sh
package=/mnt/c/Users/majax/Documents/Codex/NIST/research/reproducibility/c01_fo
export C01_WORK_ROOT=/mnt/d/CodexData/scratch
work=$C01_WORK_ROOT/c01-fo-public-replay
sh "$package/replay.sh" "$work"
```

Utiliser un nouveau nom de sous-dossier pour chaque rejeu indépendant. Sur un autre PC, choisir une autre valeur de `C01_WORK_ROOT` en dehors du dépôt. Le script refuse de réutiliser un dossier non créé par ce lot. Il ne supprime aucun fichier. Les journaux du rejeu restent dans le sous-dossier choisi.

Une contre-lecture a observé un échec au premier passage sur une obligation de la preuve générique amont, puis un succès avec les mêmes sources et la même configuration. La cause exacte n'a pas été établie. Le script public refuse d'écraser un journal existant : en cas d'échec, conserver le dossier et choisir un nouveau sous-dossier pour un autre essai. La réussite du rejeu public a été constatée dans un dossier neuf sur le PC du projet.

Le rejeu compile les sources génériques épinglées, les lemmes de finitude, d'énumération explicite et de cardinalité des 32 octets, puis l'adaptateur typé et son audit d'import. Il exige l'absence de cache `.eco` avant et après compilation et vérifie que les neuf obligations techniques du clone, `conclusion_fo_mlkem` et le lemme cardinal sont présentés comme **lemmes** dans l'audit. Les autres prémisses ne deviennent pas des conclusions numériques par cette opération.

## Sources et portée

- Formosa `formosa-libjade` : commit `519f154039dbc3af58d638c812843b274cce4552` ; SHA-256 de `FO_MLKEM.ec` : `c3fa37f651119db9116028ee3db0c542cb859a2d9e4a4d36fe3adff716d70071`.
- Jasmin : tag `v2026.09.0`, commit `7b15324a3168af0e26444a55f536c15f4080b3ea`.
- EasyCrypt : paquet Formosa `2026.10-1` ; Why3 1.8.1 ; CVC5 1.3.0 ; Z3 4.13.4. Les empreintes des archives sont dans `bootstrap.sh`.
- Le raccord mathématique et ses limites sont dans [l'argument FO conditionnel](../../../docs/ARGUMENT_FO_CONDITIONNEL_R1.md) et [l'état C01](../../../docs/ETAT_RECHERCHE_C01.md).

L'énumération `alltuples 32 W8.all_words` est explicite en logique et son cardinal vaut 2^256. La vérification n'en matérialise aucun élément. La production efficace du préfixe employé par une réduction et son coût restent des obligations distinctes. Les constantes illustratives du clone ne prouvent pas qu'un adversaire concret respecte ces plafonds.
