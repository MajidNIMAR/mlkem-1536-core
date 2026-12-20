# R1 — argument FO classique conditionnel

**État : argument de construction conditionnel ; C01 concret ouvert.**
Cette note présente un résultat pour `KEM1536-DEV-Q7681-R1` avec une seule
clé honnête et un adversaire classique. Elle ne donne aucun niveau de
sécurité acquis pour le moteur Rust ou pour SHA3/SHAKE fixés.

## Jeu et source du théorème

R1 emploie le PKE exact de la [spécification](SPECIFICATION_DEV_Q7681_R1.md) :
rang 6, degré 256, `q=7681`, bruit CBD(3), `u` exact et `v` comprimé.
Dans le programme, `KG`, `A`, `N`, `H` et `J` sont des fonctions
déterministes. Le jeu EasyCrypt les garde comme **opérateurs déclarés** :
leur égalité avec les fonctions Rust n'est pas prouvée. La dérivation
`G(m,H(ek))`, qui produit la clé et la graine de chiffrement, est
modélisée par une fonction aléatoire indépendante. Cette idéalisation
définit un jeu de recherche ; elle n'est pas une propriété démontrée
de SHA3-512 fixé.

Le [théorème 4 d'Almeida et al.](https://eprint.iacr.org/2024/843)
borne la transformation FO pour un PKE correct et IND-CPA et une fonction
de rejet satisfaisant son hypothèse PRF. Sa preuve EasyCrypt porte sur
sa spécification générique et ses instanciations, pas sur notre code R1.
Son jeu CCA donne le défi avant l'activation de l'adversaire et permet
ensuite la décapsulation adaptative. Le jeu local autorise également des
requêtes avant le défi. Un lemme de couplage distinct borne le passage
entre ces deux jeux, sous correction du PKE et message de défi uniforme.

## Saut pré-défi vérifié dans le jeu source

Le [rejeu EasyCrypt](../research/reproducibility/c01_fo/README.md)
formalise maintenant ce saut pour le jeu CCA source mathématique R1,
avec la même fonction `G` idéale totale et le même adversaire adaptatif.
Ici `CCA_ideal` abrège le jeu post-défi `CCA` paramétré par
`R1OracleKEM` et `PrephaseEnvelope(A)`, et non le théorème FO déjà
instancié pour toutes les hypothèses cryptographiques de R1.
Pour chaque entier `q >= 0`, le théorème
`source_gap_correction_overflow` établit :

```text
|Pr[FullPre.res] - Pr[CCA_ideal.res]|
  ≤ Pr[R1HonestCorr.corr] + q/2^256
    + Pr[R1PreHitGame.|qs|>q].
```

`qs` ne compte que les appels Decaps avant le défi. L'énoncé suppose
explicitement la terminaison de `A.pre` et `A.post` pour les oracles
admissibles, ainsi que celle de l'appel concret `UnblockedBad.W.post`.
Il n'impose pas de plafond déterministe : le risque de dépassement est
conservé dans le membre droit. Il s'agit d'une borne de **saut de jeu**,
pas de l'avantage IND-CCA final. La composition formelle avec le théorème
FO apparaît ci-dessous ; ses hypothèses quantitatives restent ouvertes.
`R1HonestCorr` utilise toujours des échantillonneurs déclarés sans loi
probabiliste qui permettrait d'importer directement `δ_004`.

## Composition vérifiée avec le théorème FO complet

Le théorème EasyCrypt `source_fo_full_conditional` du
[rejeu FO](../research/reproducibility/c01_fo/README.md) applique
maintenant `conclusion_fo_mlkem(PrephaseEnvelope(A))` au clone `Codec`
dont les codecs et la PKE mathématique sont définis. Il établit,
sous toutes ses prémisses écrites dans le fichier source :

```text
|Pr[FullPre(A).res] - 1/2|
  ≤ F_FO(A, q_H=65536) + Pr[R1HonestCorr.corr]
    + cap/2^256 + Pr[R1PreHitGame.|qs|>cap].
```

`F_FO` désigne exactement les huit contributions affichées dans le
théorème et son audit : deux biais CPA avec coefficient 2, trois
probabilités de correction avec coefficient `2q_H+3`, une quatrième
probabilité de correction, l'écart PRF du rejet, et le terme de domaine
des messages `2(2q_H+2) ε_msg`. Les hypothèses portent sur le compteur H
pour tous les oracles admissibles, la terminaison, les identités de
hachage de clé publique et de rejet, et les restrictions de module de
l'adversaire. `cap` borne seulement la liste Decaps pré-défi dans le
terme de débordement ; il n'est pas le compteur H. La règle de budget
du clone `Codec` permet d'obtenir le contrat H depuis des certificats
Hoare des deux phases, mais ces certificats restent à fournir pour la
classe d'adversaires étudiée.
Deux lemmes universels supplémentaires prouvent aussi le passage de ces
certificats aux deux prémisses `guess` exactes de FO pour le même
adversaire, y compris le type à deux oracles. Leur preuve et leur audit
d'import passent 60/60 et 5/5 obligations. Cela ne fournit pas les
certificats des phases eux-mêmes ni un avantage numérique.

La preuve source a passé 155/155 obligations et son audit d'import 4/4.
Elle ne donne aucune valeur aux avantages CPA, correction et PRF induits,
ne prouve pas la loi des échantillonneurs seedés, ni le passage du modèle
à `G` idéal vers SHA3/SHAKE fixées et le binaire Rust. **C01 concret
reste ouvert.**

## Correction seedée dans un jeu idéal distinct

Trois sources EasyCrypt prouvent la borne
`P_seedé(échec) ≤ P_indépendant(échec)+2^-256`, avec la conversion CBD(3)
définie depuis 192 octets uniformes par polynôme. Ce résultat ne
remplace pas le terme `Pr[R1HonestCorr.corr]` du théorème composé : les
lois de `kg_expand` et `noise_poly` y restent déclarées, et le lien à
`δ_004` reste à formaliser. Il n'établit rien pour SHAKE fixé.

Une identité déterministe vérifiée dans EasyCrypt ramène le décodage
mathématique, après les codecs 13 bits et la compression 5 bits, au
message encodé plus le bruit d'anneau et le résidu exact de compression.
La matrice se simplifie dans cette équation. Cette identité rapproche
le terme de correction de l'événement étudié par le certificat.

Un second lemme EasyCrypt prouve que `recover_message(message_poly(m)+err)`
rend `m` si les 256 coefficients centrés de `err` restent dans
`[-1919,1919]`. Son audit séparé a passé 6/6 obligations après 82/82
pour la source. La condition est reliée à l'identité précédente :
hors de l'événement de bruit dépassant le seuil, l'erreur totale reste
dans la fenêtre de décodage. Cette implication est maintenant démontrée
pour toute paire de clés sérialisée et tout message dans le modèle PKE
défini : un échec implique un coefficient centré du bruit de la paire
de clés hors de `[-1799,1799]`. La spécialisation à la génération
honnête identifie ce bruit aux rôles et nonces R1. Les preuves sont
publiées avec leurs audits d'import. Leur portée est déterministe ;
elles ne donnent aucune probabilité pour l'échantillonnage seedé.

Dans le jeu où les 25 polynômes CBD(3) sont indépendants, chaque
coefficient du bruit signé est la somme de 3 072 produits de deux
coefficients CBD(3) et d'un coefficient CBD(3) supplémentaire. Pour un
coefficient de sortie fixé, chaque entrée apparaît dans une seule de
ces paires ; les signes de la convolution négacyclique et de la
soustraction ne changent pas la loi symétrique des produits. Le lecteur
public `verify_cbd_independent.py` contrôle les indices pour les 256
coefficients, les MGF rationnelles et la fraction du certificat
`δ_004`. Avec `z=13/10`, l'inégalité exponentielle et la réunion des
256 événements donnent le majorant rationnel
`δ_004 = 2·256·MGF_produit(z)^3072·MGF_CBD(z)/z^1800 < 2^-310`
**dans ce jeu indépendant**, sous le lien entre cette convolution
entière et le bruit d'anneau de la PKE. Ce lien de congruence est
maintenant prouvé dans EasyCrypt pour les 25 blocs CBD(3), avec un
audit d'import séparé ; le lecteur du certificat épingle ces nouvelles
sources. Le seuil d'échec est aussi une implication prouvée du modèle
PKE. La majoration probabiliste exacte de l'événement EasyCrypt et le
transfert aux graines et fonctions fixées restent distincts.
Un second pont prouve la loi d'un vecteur de six bruits CBD idéaux comme
image de six blocs uniformes de 192 octets et établit que l'événement
de bruit dans cette représentation implique la queue entière signée.
Une preuve probabiliste distincte majore le premier événement par le
second dans le jeu des 25 blocs indépendants.
Une nouvelle preuve EasyCrypt établit aussi l'égalité de probabilité du
jeu complet à cinq tirages avec le jeu de 25 blocs, puis l'implication
`Pr[BadAlone] ≤ Pr[ByteBadSigned]`. Elle n'utilise pas d'inverse du
codec CBD. L'inégalité MGF pour la queue signée n'est pas encore
formalisée dans EasyCrypt ; le lecteur Python vérifie son calcul
rationnel exact et la justification mathématique repose sur les
indépendances de coefficients contrôlées séparément.
Un théorème EasyCrypt audité rattache désormais le jeu `ByteBadSigned`
à une borne d'union exacte : si chaque coefficient dépasse le seuil
avec probabilité au plus `tail`, l'événement global est au plus
`256 × tail`, sans indépendance entre les 256 événements. La borne MGF
par coefficient, qui permettrait de substituer la valeur rationnelle
de `δ_004`, reste à prouver dans ce jeu.
Un corollaire EasyCrypt audité compose cette union avec la borne
IND-CCA source entière. Le terme de correction devient
`393227 × (256×tail_coeff + 2^-256 + eps_N)` sous la prémisse
par coefficient ; les autres termes et hypothèses de FO restent visibles.
La valeur de `tail_coeff` n'est pas attribuée par ce corollaire.

La [preuve de Stehlé (2026)](https://opencryptology.org/2026/3104/text)
établit des bornes de correction sans heuristique d'arrondi indépendant
pour les trois paramètres **standardisés** de ML-KEM, en modèle d'oracle
aléatoire. Ses valeurs numériques et son modèle de compression ne sont
pas des résultats pour R1. Ici, le résidu de `v` est majoré par son rayon
déterministe de 120 ; aucune indépendance entre ce résidu et le bruit
de déchiffrement n'est requise pour le seuil de décodage.

Une décomposition papier plus ciblée utilise l'implication
déterministe du certificat R1 : l'échec suppose qu'au moins un
coefficient du bruit dépasse le seuil certifié. Cet événement ne
dépend pas du message ni de la matrice. Sous deux avantages encore
inconnus pour les expansions KG et N, il donnerait pour le terme
`R1HonestCorr` à G idéal la majoration
`δ_004+ε_KG+ε_Npair`. Le jeu fixé ajoute un terme pour la queue de G.
Le transfert **déterministe** aux quatre expériences de correction
induites par FO est désormais prouvé dans EasyCrypt : sous trois
contrats de terminaison affichés, leur somme pondérée est au plus
`393226 * Pr[BadAlone.bad_noise]`. Ce jeu tire une clé honnête et des
coins indépendants. Le résultat ne chiffre pas sa probabilité pour
SHAKE fixé. Une preuve EasyCrypt distincte établit maintenant l'égalité
de la marginale de bruit du jeu honnête pré-défi avec `BadAlone`, sous
`G` idéal. Les avantages KG et N ne possèdent toujours pas de valeur
acquise pour R1 fixé.
Une composition EasyCrypt auditée substitue les quatre jeux et le
terme honnête dans l'inégalité IND-CCA source : le coefficient total
de `Pr[BadAlone.bad_noise]` devient `393227` sous cette égalité
honnête affichée en prémisse. Les deux CPA, le rejet, le domaine des
messages et le dépassement Decaps restent dans le membre droit.
Le théorème composé le plus récent utilise la preuve de cette égalité
et ne la demande plus en prémisse. Il remplace la probabilité abstraite
de mauvais bruit par la queue signée du jeu CBD à 25 blocs, dont la
borne `tail_bound` reste une prémisse explicite. Le saut des 25 sorties
est exprimé par `eps_N` avec budgets et admissibilité du test déclarés.
Ce jeu appelle encore les opérateurs PKE du modèle ; son nom `Fixed25`
ne certifie pas l'instanciation SHAKE du moteur Rust.
Le lecteur rationnel vérifie aussi l'arithmétique qui en résulterait
**dans le modèle idéal**, si le raccord probabiliste complet donne
`Pr[BadAlone.bad_noise] ≤ δ_004 + 2^-256` :
`393227·(δ_004+2^-256) < 2^-237`. Ce nombre ne majore ni l'avantage
IND-CCA total ni le KEM à SHAKE fixé ; les termes CPA, rejet et
transfert des fonctions restent séparés.

Un théorème EasyCrypt plus récent traite un **couplage de bruit idéal**
avec la loi réelle, éventuellement corrélée, de `(rho,sigma)=kg_expand(d)`
laissée arbitraire. Il borne l'événement seedé par le même événement
sur 25 bruits CBD indépendants plus la collision exacte `2^-256` des
graines. Il n'exige donc aucune uniformité de `sigma` dans ce modèle.
Le théorème ne construit pas la table paresseuse de l'oracle N et ne
borne pas l'écart vers SHAKE fixé ; il ne remplace pas à lui seul les
avantages de distribution dans la formule pour R1 concret.
Un énoncé audité supplémentaire place ce passage dans une inégalité
explicite avec `2^-256 + eps_N`. La valeur de `eps_N` et l'identité de
la loi du jeu FO avec son jeu intermédiaire ne sont pas établies.
Une preuve auditée supplémentaire formalise les 25 adresses distinctes
ou réutilisées du rôle `N` et égalise le jeu à oracle idéal paresseux
avec sa représentation par fonction totale. La loi conjointe de cette
fonction totale sur le calendrier R1 vers le jeu `Ideal25` demeure
ouverte, tout comme une borne calculatoire pour SHAKE fixé.

Les deux adversaires CPA et les quatre adversaires de correction du
théorème composé ont maintenant des vecteurs d'opérations PKE distincts,
recalculés sous les plafonds illustratifs de requêtes. Le quatrième
jeu de correction n'exécute pas l'adversaire CCA originel. Ces coûts
source ne sont ni des coûts physiques complets ni des bornes d'avantage
sur les jeux Module-LWE induits.

## Borne de construction

Soit `Δ` l'écart absolu entre les probabilités de sortie dans les deux
mondes du défi. Le théorème publié utilise le biais de victoire ; la
conversion vers `Δ` multiplie son membre droit par deux. Posons
`q_G` le nombre **total** de requêtes directes à la dérivation,
`q_D,pre` le nombre maximal de requêtes Decaps avant le défi, et
`Q=6q_G+10`. Pour le jeu à dérivation idéale et la PKE mathématique
aux interfaces déclarées, la
composition papier donne, sous les conditions de jeu et de terminaison
**et sous un contrat séparé bornant la liste pré-défi par `q_D,pre`** :

```text
Δ_deux_étapes ≤ 2 ε_J + 2(Q+1) δ_COR
                + 4(2q_G+2)/2^256 + 2q_D,pre/2^256
                + 8 ε_CPA.
```

`ε_CPA` borne le biais IND-CPA du PKE exact pour tous les adversaires
induits par la réduction. `δ_COR` borne l'échec de chiffrement pour
ces adversaires de correction **et** celui créé par le pont pré-défi ;
ils reçoivent la clé PKE privée et choisissent le message avant le tirage
des coins. `ε_J` est l'avantage PRF contextuel du rejet `J(z,c)` avec
`z` uniforme secret. Les trois avantages doivent être évalués aux
ressources complètes des adversaires produits, pas seulement à celles
de l'adversaire CCA initial. Le coefficient `Q` est une perte de preuve,
pas un compte d'opérations. Le plafond `q_D` des requêtes Decaps
**totales** (avant et après le défi) entre dans ces ressources, même
s'il n'apparaît pas explicitement dans le membre droit de la formule.
Le théorème EasyCrypt importé ne compte pas les appels à `O.dec` : sa
constante `qD` déclarée ne certifie pas ce plafond. Ici `q_D` est donc
une restriction déterministe externe sur les traces adverses, à établir
et à répercuter dans les budgets des réductions avant tout chiffrage
concret. Les lemmes symboliques et les calculs **conditionnels** qui
supposent cette restriction restent dans leur portée annoncée.
Une instrumentation EasyCrypt ultérieure compte les appels dans un jeu
arrêté au plafond et vérifie son invariant de correction partielle. Elle
ne démontre pas de plafond pour le jeu `CCA.main` original ni ne borne
la probabilité de franchir le plafond ; la restriction reste externe.
Le théorème de traces EasyCrypt utilise actuellement le nombre maximal
de pas `pre_fuel` pour son terme de rencontre ; remplacer celui-ci par
`q_D,pre` dans la composition papier exige en outre une borne sur la
longueur effective de la liste des Decaps pré-défi. Ce contrat n'est
pas démontré par la seule enveloppe de phases.

Deux ponts de jeux précisent les hypothèses du PKE :

```text
ε_CPA ≤ ε_KG,CPA + ε_Enc,CPA + ε_HMLWE6 + ε_HMLWE7
δ_COR ≤ δ_004 + ε_KG,COR + ε_Enc,COR,   δ_004 < 2^-310.
```

Les termes `HMLWE6/7` concernent la matrice produite par SHAKE128 à
partir de la graine publique R1 ; ils ne sont pas les jeux à matrice
uniforme. Les avantages `KG` et `Enc` mesurent leurs expansions dans
les **contextes différents** CPA et COR, avec les autres fonctions
publiques accessibles. La seconde ligne ne reprend pas une hypothèse
CPA dans un jeu où l'adversaire connaît la clé privée. La borne
`δ_004` est le [certificat de bruit](LIEN_CERTIFICAT_PROGRAMME_R1.md)
pour des bruits CBD(3) indépendants ; les deux avantages COR sont
nécessaires pour revenir aux sorties fixées du programme.

Sous les plafonds illustratifs `q_G=2^16`, `q_D≤2^16` et donc
`q_D,pre≤2^16`, on a
`Q=393226`. Le [lecteur arithmétique](../research/check_fo_conditional.py)
vérifie que la partie connue de la borne est très inférieure à `2^-130`.
Par exemple, les trois **conditions supplémentaires** suivantes
suffiraient à obtenir `Δ_deux_étapes<2^-128` dans ce seul jeu à `G` idéal :

```text
ε_J < 2^-131
ε_KG,COR + ε_Enc,COR < 2^-130 / [2(Q+1)]
ε_KG,CPA + ε_Enc,CPA + ε_HMLWE6 + ε_HMLWE7 < 2^-133.
```

**Aucune de ces trois conditions n'est établie pour R1 aux ressources
composées.** Le nombre `128` est ici un seuil de calcul conditionnel,
pas un niveau de sécurité mesuré, prouvé ou revendiqué.

## Périmètre restant à établir

Un adaptateur EasyCrypt typé a depuis été vérifié et importé séparément :
il fixe les tailles des objets R1, la loi uniforme des messages et une
énumération explicite dont le cardinal satisfait la condition du théorème
pour les plafonds illustratifs. Un second adaptateur fixe l'anneau
`Z_7681[X]/(X^256+1)` et le rang 6, définit l'algèbre PKE et prouve
l'identité du bruit de déchiffrement avant décodage. Les codecs 13/5/1 bits
et le résidu coefficientiel de compression sont maintenant définis et
vérifiés dans ce modèle ; une réalisation indexée du préfixe de messages
est aussi reliée à l'énumération du clone. Un
[modèle de contrôle KEM](../research/reproducibility/c01_kem_control/README.md)
définit KeyGen, Encaps et Decaps sur cette PKE et vérifie l'accord honnête
sous correction explicite. Son lecteur de source épinglé contrôle une
partie limitée du validateur Rust. Une
[variante d'échantillonnage](../research/reproducibility/c01_sampler/README.md)
définit aussi la conversion des octets du rôle `N` en bruit CBD(3), ainsi
qu'une comparaison mathématique plafonnée pour le rôle `A`. La source des
octets XOF, sa distribution et la matrice dans le clone restent déclarées.
Les fonctions de hachage et le rejet restent des interfaces déclarées ; le programme
Rust n'est pas formellement rattaché. Son
[lot public de rejeu](../research/reproducibility/c01_fo/README.md)
permet de vérifier cette portée. Un inventaire des opérations
visibles de ses réductions existe ; un complément borne leurs appels PKE
source-visibles et une branche de repli, après contre-lecture interne.
Le rejeu ajoute désormais l'égalité des deux jeux mathématiques
`CCA.main`, pour l'adversaire admissible sous oracle partagé et sous
identités explicites du hachage de clé publique et du rejet. Cette
égalité seule ne liait pas le jeu local à deux phases ; le saut source
vérifié ci-dessus traite maintenant ce point sous `G` idéal et avec
ses prémisses annoncées. Les fonctions fixées et le programme exécuté
restent hors de ce raccord.
Un lemme EasyCrypt borne la rencontre pré-défi pour une liste et une fonction
de défi fixées avant un message uniforme de 32 octets :
`Pr[rencontre] ≤ Pr[erreur de déchiffrement] + q_pre/2^256`. Un modèle de
traces ultérieur intègre des requêtes adaptatives dans les deux phases et
borne dans les deux sens l'écart de ses jeux sous une correction conjointe
symbolique. Son setup et ses oracles n'ont pas encore été identifiés au jeu
FO source ; la correction R1 demeure non chiffrée. L'enveloppe formelle
compose des budgets de requêtes directes et la terminaison, sans établir
l'équivalence du modèle à deux phases au jeu FO ou le coût total.
Il manque toujours un budget complet en
temps, mémoire, préparation et requêtes sur une cible précise. Un petit
rejeu Rust/référence confirme des cas de fonctionnement sans prouver
l'équivalence universelle du programme. Le transfert de `G` aléatoire
vers SHA3-512 fixé, les avantages cryptographiques ci-dessus et une
analyse quantique applicable restent ouverts. **C01 concret demeure
ouvert ; R1 reste expérimental et non qualifié pour la production.**
