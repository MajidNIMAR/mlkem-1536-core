# Rejeu EasyCrypt de l'argument FO typé

Le rejeu relie maintenant le jeu CCA source à préphase authentique au jeu
CCA mathématique après défi utilisant `R1OracleKEM`, avec la même fonction
`G` idéale totale et le même
adversaire classique adaptatif. Pour tout entier `q >= 0`, le théorème
`source_gap_correction_overflow` majore l'écart absolu de leurs
probabilités de sortie par :

```text
Pr[R1HonestCorr.corr] + q/2^256 + Pr[R1PreHitGame.|qs|>q].
```

`qs` journalise les appels Decaps pré-défi. La preuve expose la
terminaison de `A.pre` et `A.post` pour les oracles admissibles et une
prémisse distincte de terminaison de l'appel concret `UnblockedBad.W.post`.
Des sources et audits d'import séparés vérifient le saut du jeu source,
l'égalité des événements dans les deux arrangements, la rencontre
pré-défi, la marginale de correction et la conservation du mauvais
événement après le défi.

Cette borne concerne seulement le saut de jeu sous `G` idéal. La loi
probabiliste des échantillonneurs déclarés, les avantages aux ressources
induites, les fonctions SHA3/SHAKE fixées et le programme Rust restent
à justifier. **C01 concret reste ouvert.**

Le rejeu vérifie également l'égalité des deux challengers CCA des clones
`Explicit` et `Codec`, puis transporte la borne du jeu source jusqu'au
challenger exact `FO_K` du clone `Codec` sous les identités de hachage de
clé publique et de rejet écrites comme prémisses. Trois autres lemmes
contrôlent le compteur H de ce clone : les contrats Hoare des phases
`pre` et `post` impliquent le plafond FO lorsque leur somme le respecte,
et leur terminaison implique celle de l'enveloppe, y compris au type à
deux oracles exact du théorème. Les contrats des
phases, les coûts des réductions et leurs avantages restent à établir.

`R1_Source_FO_FullBound.ec` importe et applique réellement le théorème
`conclusion_fo_mlkem` au challenger du clone `Codec`, avec l'enveloppe
du même adversaire à deux phases. Le théorème `source_fo_full_conditional`
conserve les huit contributions de FO et les trois termes du saut du
jeu source ; son audit d'import les affiche en entier. La preuve source
a passé 155/155 obligations et l'audit 4/4 dans une capsule scellée.
Le plafond H du clone vaut 65 536, tandis que le plafond Decaps pré-défi
du saut source reste un paramètre séparé. Les hypothèses de ressources,
les avantages cryptographiques et le passage aux fonctions fixées
demeurent ouverts. **C01 concret n'est pas fermé par ce théorème.**

`R1_FO_Phase_Contracts.ec` transporte universellement les certificats
Hoare et de terminaison des deux phases aux deux prémisses du théorème
FO pour le même adversaire. Son audit d'import et la source passent
5/5 et 60/60 obligations. Les certificats des phases restent des
hypothèses à vérifier pour la classe d'adversaires concernée ; le
plafond Decaps n'est pas remplacé par le plafond H.

Le rejeu inclut enfin trois sources EasyCrypt et trois audits d'import
pour un jeu **idéal** de correction seedée. La conversion CBD(3) est
définie sur 192 octets uniformes par polynôme, et les rôles de nonce
suivent R1. Les lemmes donnent
`P_seedé(échec) ≤ P_indépendant(échec)+2^-256`. Le pont vers
`R1HonestCorr`, l'import de `δ_004` et SHAKE fixée ne sont pas prouvés.
Le contrôle Python `verify_cbd_independent.py` épingle les sources
publiques, vérifie la partition des bits en coefficients CBD(3), les
25 tirages indépendants, les 3 072 paires distinctes de chaque coefficient
de la convolution négacyclique et la symétrie des signes, puis recalcule
exactement les MGF et la fraction de `δ_004`. Il contrôle la loi d'entrée,
le comptage des facteurs et l'arithmétique du certificat,
sans prouver la majoration de l'échec du jeu EasyCrypt par ce certificat.

`R1_Noise_Only_Deterministic.ec` prouve maintenant une identité
**déterministe** du décodage PKE mathématique R1 : après l'aller-retour
des vecteurs 13 bits et la compression 5 bits de `v`, l'échec de
`decrypt_total` équivaut à l'échec de `recover_message` sur le message
encodé additionné du bruit `eᵀr − sᵀe1 + e2` et du résidu exact de
compression, dans l'anneau modulo 7681. La matrice s'annule par
l'algèbre du modèle ; l'énoncé est universel pour ses paramètres PKE et
ne suppose aucune loi de graines. L'audit d'import imprime les cinq
lemmes, et `replay.sh` les recompile dans un dossier de travail neuf sous
`C01_WORK_ROOT`, avec journaux conservés hors du dépôt. Certains
journaux locaux ont signalé des avertissements de chargement de plugins
Why3 malgré 100 % d'obligations vérifiées ; le rejeu les signale sans
les masquer. Cette identité **ne borne pas** une probabilité d'échec :
le raccord du bruit modulo 7681 au bruit signé entier du certificat
`δ_004`, l'application du seuil au bruit source, les sorties SHA3/SHAKE fixées et le binaire
Rust restent à établir. **C01 concret reste ouvert.**

`R1_Decode_Safety.ec` ajoute une fenêtre de décodage **déterministe** :
pour tout message de 32 octets et tout polynôme d'erreur, si ses 256
coefficients centrés sont compris entre `−1919` et `1919`, le décodage
de `message_poly(m)+err` rend exactement `m`. La preuve EasyCrypt a
passé 82/82 obligations et son audit d'import séparé 6/6 ; le rejeu
public recompile les deux sources et conserve les journaux. Ce lemme
ne démontre pas que le bruit `noise_eta+compression_delta` satisfait
la fenêtre avec une probabilité donnée. Le pont vers le bruit signé du
certificat et les distributions de graines reste ouvert.

Ce lot rejoue la preuve générique FO publiée par [Almeida et al.](https://eprint.iacr.org/2024/843), puis vérifie des adaptateurs pour le profil expérimental R1 : tailles et types, algèbre de la PKE, codecs 13/5/1 bits et énumération bornée des messages. Les audits importent les théorèmes depuis un second fichier : cette étape détecte notamment une preuve laissée ouverte à la fin d'un clone. Le modèle de traces à deux phases ancien reste séparé du jeu FO source ; le nouveau raccord du jeu source à une préphase abstraite est décrit ci-dessous.

Le script compile aussi le [contrôle KEM R1](../c01_kem_control/README.md),
qui définit les opérations sur la PKE mathématique et les codecs. Ses
lemmes fonctionnels ont une prémisse explicite de correction ; ils ne
convertissent pas la preuve FO générique en borne pour le programme Rust.
Il compile enfin une [variante d'échantillonnage](../c01_sampler/README.md)
où la conversion des octets de bruit est définie, tandis que leurs sources
SHAKE et la matrice restent déclarées.

Le rejeu inclut aussi `R1_FO_KEM_Operations.ec` et un raccord du jeu
`CCA.main`, chacun avec son audit d'import. Ils vérifient les opérations
KeyGen, Encaps et Decaps, puis l'égalité du jeu CCA complet entre la
construction FO générique et le KEM sur la PKE mathématique R1, avec le
même oracle et le même adversaire adaptatif. Les identités du hachage de
clé publique et du rejet entre les deux modèles sont des prémisses
explicites. Aucune borne pour les fonctions fixées ou le moteur Rust
n'en découle.

La preuve concerne un jeu classique à dérivation aléatoire. L'adaptateur PKE prouve l'identité algébrique du bruit de déchiffrement avant décodage ; l'extension codec définit les encodages et prouve un résidu centré maximal de 120 pour la compression 5 bits. Les fonctions SHA3/SHAKE fixées, l'échantillonnage seedé, le rejet et le programme Rust restent des interfaces non démontrées. Pour les plafonds illustratifs choisis, l'énumération des messages, sa condition de cardinalité et un préfixe calculable sont prouvés. Le théorème conserve un compteur des requêtes directes à H, ainsi que des prémisses de terminaison, correction, avantage CPA et rejet. Il ne certifie pas de plafond Decaps : la constante `qD` déclarée dans sa source n'est pas utilisée par le théorème, et les caps Decaps des lecteurs de ressources sont des conditions externes. **Ce lot ne ferme pas C01 concret et ne donne aucun niveau de sécurité à R1.**

## Rejeu

Prévoir WSL Ubuntu 22.04 (ou un environnement Linux compatible), `git`, `curl`, `dpkg-deb`, `python3`, `sha256sum` et PRoot exécutable. Les archives de l'outillage sont téléchargées sous une racine temporaire explicite, puis vérifiées par SHA-256. Aucune installation globale n'est effectuée.

Depuis la racine du dépôt sous WSL, définir `C01_WORK_ROOT` vers un
répertoire de travail temporaire autorisé avant le rejeu :

```sh
package="$PWD/research/reproducibility/c01_fo"
: "${C01_WORK_ROOT:?Set C01_WORK_ROOT to an authorized scratch directory}"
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
opérateurs sont déclarés dans deux modèles distincts. Les trois lemmes
d'opérations ne suffisent pas seuls à transférer une propriété du jeu
IND-CCA ; le raccord du jeu complet est donné ci-dessous.

## Raccord du jeu CCA mathématique

`R1_FO_CCA_Game_Binding.ec` prouve `fo_r1_cca` : pour un adversaire
classique adaptatif dans l'interface FO et un même oracle aléatoire,
`CCA.main` a la même probabilité de sortie dans la construction FO
générique et dans le KEM mathématique R1. L'invariant couple l'état
global du challenger, de l'adversaire et de l'oracle, y compris les
réponses Decaps. Le rejeu local sur EasyCrypt 2026.10-1 a passé
38/38 obligations ; l'import indépendant
`Audit_R1_FO_CCA_Game_Binding.ec` en a passé 4/4 et imprime les deux
prémisses d'identité du hash de clé publique et du rejet.

Le jeu FO publié lance cet adversaire après la génération du défi ; le
modèle de traces à deux phases et sa correction conjointe ne sont pas
liés par ce lemme seul. Les distributions de graines du programme, SHA3/SHAKE fixées,
les avantages PKE et rejet aux ressources induites, le coût de la réduction
et l'équivalence au source ou au binaire Rust restent à établir.
**C01 concret reste ouvert ; aucun niveau de sécurité n'est attribué à R1.**

## Couplage du jeu CCA avec une table idéale totale

`R1_Eager_CCA_Direct.ec` prend le jeu `CCA.main` mathématique R1 déjà
raccordé ci-dessus, conserve son adversaire adaptatif et prouve l'égalité
de sa probabilité de sortie lorsque l'oracle `G` paresseux est représenté
par une fonction aléatoire totale. Un premier lemme absorbe une
initialisation redondante de l'oracle ; deux lemmes de la bibliothèque
EasyCrypt établissent ensuite le couplage des représentations. Le rejeu
local a vérifié 74/74 obligations et l'import indépendant
`Audit_R1_Eager_CCA_Direct.ec` en a vérifié 6/6.

La table totale a un domaine de `2^512` entrées. Elle sert uniquement au
raisonnement probabiliste : sa matérialisation et son temps de calcul ne
sont ni proposés ni imputés à une réduction efficace. Dans l'enveloppe
du jeu FO, la préphase de l'adversaire est encore exécutée **après** la
création du défi, même si ses octets lui sont cachés. Ce lemme ne relie
donc pas le vrai jeu pré-défi, ne remplace pas l'oracle par SHA3-512 fixé
et ne qualifie pas le programme Rust. **C01 concret reste ouvert.**

## Raccord de la préphase au jeu CCA source

`R1_Source_Prephase_AFree.ec` reprend la même instance d'oracle idéale
totale et le même clone FO que le certificat précédent. Il établit,
pour un adversaire abstrait admissible, l'égalité du vrai ordre pré-défi
avec un jeu où le défi est calculé d'abord mais où la décapsulation
pré-défi reste autorisée. Un autre lemme relie exactement le jeu CCA
source avec oracle paresseux au jeu où ce chiffré est déjà bloqué.
Le cinquième énoncé exprime l'écart entre ces deux traitements par une
identité de probabilités, **sans le majorer**. Le rejeu local scellé et
contre-lu a passé 182 obligations pour la source, 41 pour son application
externe à un autre adversaire abstrait et 8 pour l'audit d'import.

Le script public compile les trois fichiers et refuse les diagnostics
critiques ou les axiomes imprimés par l'audit. Ce raccord ne borne pas
la rencontre pré-défi, la correction seedée, les avantages cryptographiques
aux ressources composées, ni le passage à SHA3/SHAKE fixées et au moteur
Rust. **C01 concret reste ouvert.**

## Borne du jeu source instrumenté avant le défi

`R1_Source_PreHit_Pointwise.ec` définit le chiffré du défi R1 sur la PKE
mathématique et donne la borne pour un transcript fixé. Le jeu
`R1_Source_PreHit_Game.ec` exécute `A.pre(pk)`, journalise chaque requête
Decaps avant sa réponse, puis tire uniformément le message du défi.
`R1_Source_PreHit_FullBound.ec` relève la borne dans ce jeu probabiliste
sans supposer un plafond déterministe de requêtes ni la terminaison de
`A.pre` :

```text
Pr[R1PreHitGame.hit]
  <= Pr[R1PreHitGame.corr] + q/2^256 + Pr[R1PreHitGame.|qs|>q], q >= 0.
```

Les deux audits d'import réimpriment les lemmes et le programme. Le
rejeu public compile les trois sources et les deux audits dans l'ordre
des dépendances, exige 100 % des obligations, les lemmes attendus et
l'absence de diagnostic critique, de `no object`, d'axiome imprimé par
les audits et de cache `.eco`. Une capsule locale scellée a passé ces
preuves et son vérificateur de sources et journaux ; le premier rejeu
public combiné de ce lot a également réussi sur le PC du projet.

Ce lemme isolé concerne uniquement `R1PreHitGame` ; son raccord au jeu
CCA source est traité par les preuves suivantes. Un budget concret `q`,
une borne numérique de `Pr[corr]` pour les fonctions fixées, les coûts
de réduction et le lien au moteur Rust restent ouverts. **C01 concret
reste ouvert.**

## Événement CCA et marginale de correction

`R1_Bad_Event.ec` prouve l'égalité des probabilités de l'événement
pré-défi entre les deux jeux CCA source ; son audit importe l'énoncé et
ses restrictions. `R1_Correction_Marginal.ec` isole la correction du
chiffré honnête du jeu instrumenté sous fonction `G` idéale totale. Son
égalité suppose explicitement que la préphase de l'adversaire termine
pour les oracles admissibles. Les deux jeux et les audits sont compilés
dans le rejeu public avec leurs dépendances et la présence des lemmes
contrôlées.

Ces énoncés pris isolément ne relient pas l'événement CCA au journal pré-défi.
`R1HonestCorr` utilise des opérateurs d'échantillonnage encore déclarés
sans loi probabiliste ; le certificat numérique de bruit ne s'y applique
donc pas directement. Aucun de ces lemmes n'attribue un niveau de sécurité
au programme Rust ou aux fonctions SHA3/SHAKE fixées. **C01 concret reste
ouvert.**

## Pont événementiel et saut source composé

`R1_PreHit_Bridge.ec` relie le drapeau du préfixe CCA aux requêtes
Decaps journalisées dans `R1PreHitGame`, avec le même adversaire et la
même table `G` idéale. `R1_Post_Phase_Invariant.ec` vérifie que la phase
post-défi conserve ce drapeau. Sous terminaison explicite de `A.post`,
`R1_Post_Phase_Lossless.ec` et
`R1_Post_Suffix_Bridge_Direct.ec` permettent d'identifier la
probabilité du mauvais événement du jeu complet à celle de son préfixe.
Chaque source a son audit d'import indépendant.

Le théorème `source_gap_correction_overflow` de
`R1_Source_Composition_Full.ec` importe ces ponts, l'égalité des deux
jeux à mauvais événement, la borne de rencontre et la marginale de
correction. Pour `q >= 0`, il établit, avec ses prémisses de terminaison
affichées :

```text
|Pr[FullPre.res] - Pr[CCA_ideal.res]|
  <= Pr[R1HonestCorr.corr] + q/2^256
     + Pr[R1PreHitGame.|qs|>q].
```

Cette preuve chiffre le saut du jeu source **dans le modèle idéal**.
Elle ne donne pas une borne numérique pour la correction seedée, les
avantages du PKE ou du rejet aux ressources induites, ni le passage
à SHA3/SHAKE fixées et au moteur Rust. **C01 concret reste ouvert.**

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

Dans la formule de traces ci-dessous, `q_pre` désigne le plafond de pas
`pre_fuel`, pas le nombre effectif de requêtes Decaps pré-défi. Passer
à ce dernier exige une borne supplémentaire sur la longueur de la liste
correspondante ; la constante `qD` du clone ne l'établit pas.

`FO_Bounded_Prefix.ec` et `FO_Bounded_Explicit.ec` prouvent que le premier message libre apparaît dans les `2 * cap_q + 3` premiers éléments de l'énumération explicite sous l'invariant de liste annoncé. `R1_Enum_Index.ec` prouve qu'un calcul en 32 étapes produit exactement l'élément d'indice `i` de cette même énumération pour tout `0 <= i < 2^256`. `prefix_control.py` vérifie les 131 075 indices du préfixe illustratif et cinq cas de sélection. Ces preuves ne donnent pas le temps ou la mémoire de pointe de toutes les réductions sur une architecture cible.

`R1_Two_Stage_Trace.ec` modélise des réponses G et Decaps adaptatives avant et après le défi. Ses jeux « full » et « post » conservent les requêtes Decaps pré-défi ordinaires, sauf que « post » bloque déjà le futur chiffré du défi pendant cette phase. Sous une distribution de setup sans perte de masse, un message de défi uniforme indépendant et une correction conjointe `Corr_joint`, il borne dans les deux sens par `2 * (Corr_joint + q_pre / 2^256)` l'écart entre les **différences signées de succès des deux mondes de clé** dans les jeux « full » et « post ». `Audit_R1_Two_Stage_Trace.ec` importe les deux énoncés ; `R1_FO_Prephase_Envelope.ec` type l'enveloppe de deux phases dans l'interface FO source. `R1_FO_Prephase_Budget.ec` compose, sous contrats de phase, le compteur de requêtes G directes et la terminaison de cette enveloppe. Il ne prouve ni ces contrats, ni les appels G internes ou les budgets complets. Le setup et ses oracles sont des paramètres du modèle, pas la distribution R1 ni la table d'oracle FO démontrées. Le lien entre l'enveloppe, le modèle de traces et le jeu source reste ouvert.

## Sources et portée

- Formosa `formosa-libjade` : commit `519f154039dbc3af58d638c812843b274cce4552` ; SHA-256 de `FO_MLKEM.ec` : `c3fa37f651119db9116028ee3db0c542cb859a2d9e4a4d36fe3adff716d70071`.
- Jasmin : tag `v2026.09.0`, commit `7b15324a3168af0e26444a55f536c15f4080b3ea`.
- EasyCrypt : paquet Formosa `2026.10-1` ; Why3 1.8.1 ; CVC5 1.3.0 ; Z3 4.13.4. Les empreintes des archives sont dans `bootstrap.sh`.
- Le raccord mathématique et ses limites sont dans [l'argument FO conditionnel](../../../docs/ARGUMENT_FO_CONDITIONNEL_R1.md) et [l'état C01](../../../docs/ETAT_RECHERCHE_C01.md).

L'énumération `alltuples 32 W8.all_words` est explicite en logique et son cardinal vaut 2^256. La vérification ne matérialise pas l'ensemble ; l'indexeur prouve la production de chaque élément en 32 étapes dans son modèle mathématique. La réalisation binaire et les coûts totaux de la réduction restent des obligations distinctes. Les constantes illustratives du clone ne prouvent pas qu'un adversaire concret respecte ces plafonds ; en particulier, `qD` ne compte pas les appels `O.dec`.
