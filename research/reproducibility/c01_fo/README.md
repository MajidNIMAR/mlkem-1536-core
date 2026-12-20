# Rejeu EasyCrypt de l'argument FO typé

Ce lot rejoue la preuve générique FO publiée par [Almeida et al.](https://eprint.iacr.org/2024/843), puis vérifie des adaptateurs pour le profil expérimental R1 : tailles et types, algèbre de la PKE, codecs 13/5/1 bits et énumération bornée des messages. Les audits importent les théorèmes depuis un second fichier : cette étape détecte notamment une preuve laissée ouverte à la fin d'un clone. Un modèle de traces à deux phases et une enveloppe typée sont rejoués séparément ; leur équivalence au jeu FO source n'est pas établie.

Le script compile aussi le [contrôle KEM R1](../c01_kem_control/README.md),
qui définit les opérations sur la PKE mathématique et les codecs. Ses
lemmes fonctionnels ont une prémisse explicite de correction ; ils ne
convertissent pas la preuve FO générique en borne pour le programme Rust.
Il compile enfin une [variante d'échantillonnage](../c01_sampler/README.md)
où la conversion des octets de bruit est définie, tandis que leurs sources
SHAKE et la matrice restent déclarées.

Le rejeu inclut aussi `R1_FO_KEM_Operations.ec` et son audit d'import.
Ils vérifient séparément les équivalences fonctionnelles de KeyGen,
Encaps et Decaps entre la construction FO générique instanciée aux types
R1 et un KEM sur la PKE mathématique R1 avec le même oracle. Les identités
du hachage de clé publique et du rejet entre les deux modèles sont des
prémisses explicites. Le jeu `CCA.main` entier n'est pas prouvé par ces
trois lemmes ; aucune borne de sécurité pour les fonctions fixées ou le
moteur Rust n'en découle.

La preuve concerne un jeu classique à dérivation aléatoire. L'adaptateur PKE prouve l'identité algébrique du bruit de déchiffrement avant décodage ; l'extension codec définit les encodages et prouve un résidu centré maximal de 120 pour la compression 5 bits. Les fonctions SHA3/SHAKE fixées, l'échantillonnage seedé, le rejet et le programme Rust restent des interfaces non démontrées. Pour les plafonds illustratifs choisis, l'énumération des messages, sa condition de cardinalité et un préfixe calculable sont prouvés. Le théorème conserve des prémisses sur les requêtes de l'adversaire, la terminaison, la correction, l'avantage CPA et le rejet. **Ce lot ne ferme pas C01 concret et ne donne aucun niveau de sécurité à R1.**

## Rejeu

Prévoir WSL Ubuntu 22.04 (ou un environnement Linux compatible), `git`, `curl`, `dpkg-deb`, `python3`, `sha256sum` et PRoot exécutable. Les archives de l'outillage sont téléchargées sous une racine temporaire explicite, puis vérifiées par SHA-256. Aucune installation globale n'est effectuée.

Depuis la racine du dépôt sous WSL ; adapter `C01_WORK_ROOT` au besoin :

```sh
package="$PWD/research/reproducibility/c01_fo"
export C01_WORK_ROOT="$(dirname "$PWD")/.codex-data/scratch"
work=$C01_WORK_ROOT/c01-fo-public-replay
sh "$package/replay.sh" "$work"
```

Utiliser un nouveau nom de sous-dossier pour chaque rejeu indépendant. Sur un autre PC, choisir une autre valeur de `C01_WORK_ROOT` en dehors du dépôt. Le script refuse de réutiliser un dossier non créé par ce lot. Il ne supprime aucun fichier. Les journaux du rejeu restent dans le sous-dossier choisi.
Le rejeu combiné copie uniquement les sources KEM et échantillonnage ; il
n'écrit aucun journal dans ces dossiers ni dans les capsules privées.

Une contre-lecture a observé un échec au premier passage sur une obligation de la preuve générique amont, puis un succès avec les mêmes sources et la même configuration. La cause exacte n'a pas été établie. Le script public refuse d'écraser un journal existant : en cas d'échec, conserver le dossier et choisir un nouveau sous-dossier pour un autre essai. La réussite du rejeu public a été constatée dans un dossier neuf sur le PC du projet.

L'extension algébrique a rencontré le même arrêt intermittent dans la preuve amont avant d'atteindre ses nouveaux fichiers. Le bootstrap porte le délai local du solveur de 5 à 30 secondes par obligation, sans modifier les sources du théorème ; l'essai interrompu est conservé séparément. Ce réglage sert à stabiliser le rejeu sous charge, pas à renforcer l'énoncé cryptographique.

Le rejeu compile les sources génériques épinglées, les lemmes de finitude, d'énumération explicite et de cardinalité des 32 octets, puis les adaptateurs et leurs audits d'import. Il vérifie ensuite le préfixe borné, son indexeur, les codecs, le lemme de rencontre pré-défi et le modèle de traces à deux phases. Il exige l'absence de cache `.eco` avant et après compilation et vérifie que les neuf obligations techniques du premier clone, `conclusion_fo_mlkem` et le lemme cardinal sont présentés comme **lemmes**. L'audit PKE vérifie les définitions de `kg_total`, `enc_total` et `decrypt_total` ; celui des codecs vérifie leurs définitions et les bornes de compression. Les autres prémisses ne deviennent pas des conclusions numériques par cette opération.

## Raccord des opérations FO/KEM R1

`R1_FO_KEM_Operations.ec` définit `R1OracleKEM` sur la PKE et les codecs
mathématiques R1. Il couple le même état d'oracle dans la construction
FO générique et ce KEM, puis prouve `fo_r1_kg`, `fo_r1_enc` et
`fo_r1_dec`. `Audit_R1_FO_KEM_Operations.ec` importe les trois énoncés
dans un fichier indépendant et affiche leurs prémisses. Le script exige
la présence des trois lemmes, l'absence d'axiome imprimé par cet audit,
l'absence de diagnostic critique et l'absence de cache `.eco`.

L'égalité des deux opérateurs de hash de clé publique et celle des deux
opérateurs de rejet ne sont pas déduites de leurs définitions : ces
opérateurs sont déclarés dans deux modèles distincts. Aucune preuve du
jeu IND-CCA adaptatif complet, de SHA3/SHAKE fixées, de la loi des graines
ou de l'équivalence au source et au binaire Rust n'est ajoutée ici.
**C01 concret reste ouvert.**

## Pont PKE algébrique

`R1_Ring.ec` fixe `q=7681` et le quotient par `X^256+1`. `R1_PKE_Algebra.ec` fixe le rang 6 et les équations de génération, chiffrement et déchiffrement ; son lemme de bruit annule le produit matrice–secret. `R1_PKE_Semantics.ec` compose ces équations avec les tailles sérialisées et la suite de nonces R1. Le second clone FO utilise ces fonctions définies, et `Audit_R1_PKE_FO.ec` les importe séparément.

Les fonctions d'expansion et d'échantillonnage, le hachage de la clé publique et le rejet restent **déclarés**. Les nouveaux modules `R1_ByteCodec.ec`, `R1_RingCodec.ec`, `R1_VectorCodec.ec`, `R1_Quantize.ec`, `R1_PolyCompression.ec`, `R1_MessageCodec.ec`, `R1_PKE_Codec_Semantics.ec` et `R1_FO_Codec_Adapter.ec` définissent les codecs mathématiques, leurs allers-retours et le résidu de compression. Ils n'établissent ni le transfert probabiliste des graines, ni la conformité du code Rust ou du binaire. Il manque également la totalité de l'échantillonneur, une borne de correction pour les sorties effectives et les avantages CPA/COR au budget induit. Le modèle QROM et les fonctions fixées ne sont pas couverts par ce lot.

## Rencontre pré-défi : portée du lemme

`R1_PreChallenge_Hit.ec` traite un message uniforme de 32 octets tiré **après** la liste des chiffrés déjà demandés. Pour une clé secrète, une liste de taille au plus `q_pre` et une fonction de défi fixées avant ce tirage, il prouve :

```text
Pr[le chiffré du défi figure dans la liste]
  ≤ Pr[erreur de déchiffrement sur ce défi] + q_pre/2^256.
```

Le résultat est valable pour une fonction de défi arbitraire dans cette portée. `Audit_R1_PreChallenge_Hit.ec` l'importe dans un second fichier. Un modèle de traces séparé traite le prétranscript adaptatif, sans identifier ce modèle au jeu FO publié. Le terme de correction n'est pas chiffré pour la PKE fixée de R1 ; aucune borne IND‑CCA finale n'en découle.

## Énumération bornée et modèle à deux phases

`FO_Bounded_Prefix.ec` et `FO_Bounded_Explicit.ec` prouvent que le premier message libre apparaît dans les `2 * cap_q + 3` premiers éléments de l'énumération explicite sous l'invariant de liste annoncé. `R1_Enum_Index.ec` prouve qu'un calcul en 32 étapes produit exactement l'élément d'indice `i` de cette même énumération pour tout `0 <= i < 2^256`. `prefix_control.py` vérifie les 131 075 indices du préfixe illustratif et cinq cas de sélection. Ces preuves ne donnent pas le temps ou la mémoire de pointe de toutes les réductions sur une architecture cible.

`R1_Two_Stage_Trace.ec` modélise des réponses G et Decaps adaptatives avant et après le défi. Ses jeux « full » et « post » conservent les requêtes Decaps pré-défi ordinaires, sauf que « post » bloque déjà le futur chiffré du défi pendant cette phase. Sous une distribution de setup sans perte de masse, un message de défi uniforme indépendant et une correction conjointe `Corr_joint`, il borne dans les deux sens par `2 * (Corr_joint + q_pre / 2^256)` l'écart entre les **différences signées de succès des deux mondes de clé** dans les jeux « full » et « post ». `Audit_R1_Two_Stage_Trace.ec` importe les deux énoncés ; `R1_FO_Prephase_Envelope.ec` type l'enveloppe de deux phases dans l'interface FO source. `R1_FO_Prephase_Budget.ec` compose, sous contrats de phase, le compteur de requêtes G directes et la terminaison de cette enveloppe. Il ne prouve ni ces contrats, ni les appels G internes ou les budgets complets. Le setup et ses oracles sont des paramètres du modèle, pas la distribution R1 ni la table d'oracle FO démontrées. Le lien entre l'enveloppe, le modèle de traces et le jeu source reste ouvert.

## Sources et portée

- Formosa `formosa-libjade` : commit `519f154039dbc3af58d638c812843b274cce4552` ; SHA-256 de `FO_MLKEM.ec` : `c3fa37f651119db9116028ee3db0c542cb859a2d9e4a4d36fe3adff716d70071`.
- Jasmin : tag `v2026.09.0`, commit `7b15324a3168af0e26444a55f536c15f4080b3ea`.
- EasyCrypt : paquet Formosa `2026.10-1` ; Why3 1.8.1 ; CVC5 1.3.0 ; Z3 4.13.4. Les empreintes des archives sont dans `bootstrap.sh`.
- Le raccord mathématique et ses limites sont dans [l'argument FO conditionnel](../../../docs/ARGUMENT_FO_CONDITIONNEL_R1.md) et [l'état C01](../../../docs/ETAT_RECHERCHE_C01.md).

L'énumération `alltuples 32 W8.all_words` est explicite en logique et son cardinal vaut 2^256. La vérification ne matérialise pas l'ensemble ; l'indexeur prouve la production de chaque élément en 32 étapes dans son modèle mathématique. La réalisation binaire et les coûts totaux de la réduction restent des obligations distinctes. Les constantes illustratives du clone ne prouvent pas qu'un adversaire concret respecte ces plafonds.
