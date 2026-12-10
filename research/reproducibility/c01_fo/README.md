# Rejeu EasyCrypt de l'argument FO typé

Ce lot rejoue la preuve générique FO publiée par [Almeida et al.](https://eprint.iacr.org/2024/843), puis vérifie deux adaptateurs pour le profil expérimental R1 : le premier fixe les **tailles et types**, le second définit l'algèbre de la PKE dans l'anneau et au rang de R1. Chaque adaptateur importe le théorème depuis un second fichier : cette étape détecte notamment une preuve laissée ouverte à la fin d'un clone.

La preuve concerne un jeu classique à dérivation aléatoire. Le second adaptateur prouve l'identité algébrique du bruit de déchiffrement avant décodage et une identité du résidu de compression ; les fonctions SHA3/SHAKE fixées, les codecs, l'échantillonnage et le programme Rust restent des interfaces non démontrées. Pour les plafonds illustratifs choisis, l'énumération des messages et sa condition de cardinalité sont prouvées. Le théorème conserve des prémisses sur les requêtes de l'adversaire, la terminaison, la correction, l'avantage CPA et le rejet. **Ce lot ne ferme pas C01 concret et ne donne aucun niveau de sécurité à R1.**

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

L'extension algébrique a rencontré le même arrêt intermittent dans la preuve amont avant d'atteindre ses nouveaux fichiers. Le bootstrap porte le délai local du solveur de 5 à 30 secondes par obligation, sans modifier les sources du théorème ; l'essai interrompu est conservé séparément. Ce réglage sert à stabiliser le rejeu sous charge, pas à renforcer l'énoncé cryptographique.

Le rejeu compile les sources génériques épinglées, les lemmes de finitude, d'énumération explicite et de cardinalité des 32 octets, puis les deux adaptateurs et leurs audits d'import. Il vérifie ensuite un lemme séparé de rencontre pré-défi et son import indépendant. Il exige l'absence de cache `.eco` avant et après compilation et vérifie que les neuf obligations techniques du premier clone, `conclusion_fo_mlkem` et le lemme cardinal sont présentés comme **lemmes**. Le second audit vérifie les définitions de `kg_total`, `enc_total` et `decrypt_total`, ainsi que les identités algébriques importées. Les autres prémisses ne deviennent pas des conclusions numériques par cette opération.

## Pont PKE algébrique

`R1_Ring.ec` fixe `q=7681` et le quotient par `X^256+1`. `R1_PKE_Algebra.ec` fixe le rang 6 et les équations de génération, chiffrement et déchiffrement ; son lemme de bruit annule le produit matrice–secret. `R1_PKE_Semantics.ec` compose ces équations avec les tailles sérialisées et la suite de nonces R1. Le second clone FO utilise ces fonctions définies, et `Audit_R1_PKE_FO.ec` les importe séparément.

Les fonctions d'expansion et d'échantillonnage, les codecs 13/5 bits, l'encodage du message, le hachage de la clé publique et le rejet sont encore **déclarés**. Il manque notamment la preuve de terminaison de l'échantillonneur, les allers-retours des codecs, une borne de correction pour les sorties effectives, les avantages CPA/COR au budget induit et l'équivalence au moteur Rust. Le modèle QROM et les fonctions fixées ne sont pas couverts par ce lot.

## Rencontre pré-défi : portée du lemme

`R1_PreChallenge_Hit.ec` traite un message uniforme de 32 octets tiré **après** la liste des chiffrés déjà demandés. Pour une clé secrète, une liste de taille au plus `q_pre` et une fonction de défi fixées avant ce tirage, il prouve :

```text
Pr[le chiffré du défi figure dans la liste]
  ≤ Pr[erreur de déchiffrement sur ce défi] + q_pre/2^256.
```

Le résultat est valable pour une fonction de défi arbitraire dans cette portée. `Audit_R1_PreChallenge_Hit.ec` l'importe dans un second fichier. Le conditionnement sur un prétranscript adaptatif et le couplage des deux jeux CCA restent un argument séparé, non vérifié par ce lemme. Le terme de correction n'est pas chiffré pour la PKE fixée de R1 ; aucune borne IND‑CCA finale n'en découle.

## Sources et portée

- Formosa `formosa-libjade` : commit `519f154039dbc3af58d638c812843b274cce4552` ; SHA-256 de `FO_MLKEM.ec` : `c3fa37f651119db9116028ee3db0c542cb859a2d9e4a4d36fe3adff716d70071`.
- Jasmin : tag `v2026.09.0`, commit `7b15324a3168af0e26444a55f536c15f4080b3ea`.
- EasyCrypt : paquet Formosa `2026.10-1` ; Why3 1.8.1 ; CVC5 1.3.0 ; Z3 4.13.4. Les empreintes des archives sont dans `bootstrap.sh`.
- Le raccord mathématique et ses limites sont dans [l'argument FO conditionnel](../../../docs/ARGUMENT_FO_CONDITIONNEL_R1.md) et [l'état C01](../../../docs/ETAT_RECHERCHE_C01.md).

L'énumération `alltuples 32 W8.all_words` est explicite en logique et son cardinal vaut 2^256. La vérification n'en matérialise aucun élément. La production efficace du préfixe employé par une réduction et son coût restent des obligations distinctes. Les constantes illustratives du clone ne prouvent pas qu'un adversaire concret respecte ces plafonds.
