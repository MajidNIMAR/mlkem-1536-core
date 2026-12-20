# Rejeu EasyCrypt de l'argument FO typé

`R1_Duman_Delta_Conditional.ec` fournit une entrée de correction PKE
pour l'étude d'une réduction FO quantique : pour tout adversaire
terminant qui choisit le message après une clé honnête, la probabilité
d'échec est au plus `2^-300+aKG+aN12+aN13` sous les trois écarts de jeu
explicites. `R1_Duman_Finite_Selector.ec` construit un sélecteur
symbolique maximal sur les messages de 32 octets, prouve sa propriété
pour chaque clé et borne son jeu. `R1_Duman_Delta_Expectation.ec` prouve
en outre que la probabilité de ce jeu est l'espérance, sur les clés
honnêtes, du maximum des probabilités d'échec sur l'aléa de chiffrement
frais. Son corollaire conserve la borne `2^-300+aKG+aN12+aN13` et ses
trois prémisses. Les trois audits sont inclus dans le rejeu strict.
Le sélecteur est mathématique et non une réduction à coût borné ; le
raccord des rôles QROM, des ressources et des fonctions fixées reste
ouvert.
Ce résultat ne ferme pas C01 concret.

`R1_Source_FO_Dyadic300.ec` instancie maintenant la borne source à trois
jeux par le corollaire idéal entièrement numérique. Le terme de
correction y est exactement
`(cap_Q+1) × (2^-300+aKG+aN12+aN13)` ; les autres termes FO,
restrictions, ressources et hypothèses de terminaison restent visibles.
La preuve stricte, l'audit d'import et le vérificateur de capsule passent.
Les trois avantages des fonctions fixées ne sont pas bornés ; **C01
concret reste ouvert.**

`R1_MGF_Ideal_Dyadic300.ec` compose la comparaison rationnelle interne
avec la loi exacte d'un coefficient et l'union des 256 événements. Le
théorème strict `ideal_bad_dyadic300` prouve `Pr[BadAlone] ≤ 2^-300`
dans le jeu indépendant idéal, sans prémisse numérique. L'audit d'import
et le lecteur indépendant passent. Le passage au programme seedé avec
fonctions fixées reste distinct.

`R1_Source_FO_Three_Primitive.ec` compose la route à trois jeux avec la
borne IND-CCA source du même adversaire à deux phases. Le terme de
correction y vaut exactement
`(cap_Q+1) × (tail_bound+aKG+aN12+aN13)` sous ses prémisses écrites,
sans ajouter la collision une deuxième fois. Le rejet, les deux termes
CPA, les autres coûts FO, l'admissibilité et les contrats de terminaison
restent visibles. La source et l'audit sont rejoués strictement dans une
capsule scellée et inclus ici pour le rejeu public. Les trois avantages
ne sont pas numériquement justifiés pour SHA3/SHAKE fixés ; **C01 concret
reste ouvert.**

`R1_MGF_Rational_Internal.ec` prouve maintenant **dans EasyCrypt** une
borne `2^-300` pour l'union des 256 événements de la loi abstraite
indépendante. Les moments à `13/10`, les comparaisons rationnelles et la
composition des puissances sont tous dans la preuve et son audit. Cette
borne est moins serrée que le témoin `run-004` (`<2^-310`) vérifié hors
EasyCrypt. Son raccord au jeu `BadAlone` est désormais prouvé par
`R1_MGF_Ideal_Dyadic300.ec`. Aucune borne SHA3/SHAKE fixée n'en découle.

`R1_N25_Hybrid_Games.ec` donne aussi une route directe de la distribution
seedée exacte vers le jeu de correction indépendant. Trois jeux de
distinction couvrent la dérivation de la graine KG, puis les douze et
treize polynômes de bruit. La borne du mauvais événement devient la borne
idéale plus `aKG+aN12+aN13`, sous les trois prémisses de jeu affichées.
Le cas d'égalité des deux graines est inclus dans `aN12`; aucune charge
de collision supplémentaire ne doit être ajoutée à cette route. Les
comptes de requêtes source et les limites des coûts machine figurent
dans la capsule scellée `artifacts/retained/c01-n25-hybrid-games-20261220`.
Les trois avantages n'ont pas encore de borne numérique pour les
fonctions fixées. **C01 concret reste ouvert.**

`R1_Source_FO_MGF_Certificate.ec` et
`R1_CPA_FO_MGF_Instantiate.ec` composent maintenant la borne de
correction du programme idéal à 25 blocs avec le théorème IND-CCA
source. Le second certificat garde séparées les huit différences PKE ;
le terme de correction s'y simplifie exactement en `bound` avant son
coefficient FO. `R1_Real_Factor256.ec` prouve l'identité arithmétique
utilisée. Les sources, le rejeu strict, l'audit d'import et le manifeste
sont conservés dans la capsule privée
`artifacts/retained/c01-mgf-source-certificate-20261220` ; les quatre
fichiers EasyCrypt nécessaires au rejeu public sont inclus ici.
`bound` reste soumis à la comparaison rationnelle explicitée par la
preuve idéale. Les avantages PKE, le rejet, les ressources et le passage
aux fonctions fixées restent des obligations. **C01 concret reste ouvert.**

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

`R1_Correction_Bad_Marginal.ec` définit l'événement de bruit pour la
distribution de clés honnêtes exacte du clone. Avec
`R1_Correction_FO_Four.ec`, il majore la somme pondérée des quatre jeux
de correction FO par `cap_Q * Pr[BadAlone.bad_noise]`, où
`cap_Q=393226`. Trois procédures d'adversaire doivent être sans perte
de masse ; cette condition figure dans l'énoncé. Le quatrième cas est
prouvé sans cette prémisse. `R1_Honest_Bad_Conditional.ec` applique
également l'implication d'échec au jeu honnête, mais son égalité de
marginale avec `BadAlone` reste une prémisse. Les audits d'import
vérifient ces portées.
`R1_Honest_Context_Law.ec` et `R1_Honest_Bad_Exact_Law.ec` prouvent
désormais cette égalité dans le jeu FO à `G` idéal, sans prémisse
additionnelle. L'ancien lemme conditionnel reste une étape intermédiaire.

`R1_Source_FO_Bad_Composed.ec` réutilise le théorème FO complet et ces
lemmes de correction. Il donne un seul coefficient `cap_Q+1=393227`
devant `Pr[BadAlone.bad_noise]`, avec les deux termes CPA, le rejet,
le terme de domaine, la rencontre pré-défi et le dépassement Decaps
conservés. Son énoncé garde l'égalité de la marginale honnête et les
contrats de terminaison comme prémisses. Il ne leur attribue aucune
valeur ni propriété de SHA3/SHAKE fixées.
`R1_Source_FO_Ideal_Certificate.ec` compose encore cette inégalité
avec le saut symbolique vers N idéal : le terme devient
`(cap_Q+1) * (bound+2^-256+eps_N)`. `bound` est la probabilité
du mauvais bruit dans le jeu indépendant et `eps_N` le saut déclaré.
Ils restent tous deux des prémisses ; les autres termes et les
conditions de terminaison de la borne FO restent présents.
`R1_Source_FO_Tail_Certificate.ec` rassemble maintenant les raccords
probabilistes prouvés : la marginale honnête n'est plus une prémisse,
`bound` est remplacé par la prémisse précise
`Pr[ByteBadSigned] ≤ tail_bound`, et `eps_N` par le jeu à 25 sorties avec
admissibilité et budgets explicites. Le terme de correction devient
`393227·(tail_bound+2^-256+eps_N)`. Le théorème garde les deux CPA,
le rejet et les autres coûts FO. Ses opérateurs PKE restent des interfaces
mathématiques déclarées : `Fixed25` ne prouve pas l'instanciation SHAKE
fixée. C01 concret reste ouvert.

`R1_FO_Bad_Ideal_Gap.ec` expose séparément le passage du même événement
au jeu de 25 bruits idéaux : le coût est `2^-256 + eps_N`. La borne
sur `eps_N` pour les fonctions fixées, ainsi que l'égalité de la
marginale du programme FO au jeu intermédiaire, ne sont pas prouvées
par cet énoncé. `R1_FO_Actual_Law.ec` et son audit prouvent maintenant
la seconde égalité : `BadAlone` a exactement la loi du jeu qui tire
`d` et les coins indépendants puis évalue les fonctions de bruit R1
déclarées sur `kg_expand(d)`. Ils ne bornent pas `eps_N`.
`R1_FO_Actual_Ideal_Gap.ec` remplace alors la prémisse symbolique par
l'écart unilatéral entre ce programme effectif et le jeu seedé idéal.
Son audit vérifie la substitution ; aucune borne de cet écart pour
SHAKE fixé n'est attribuée.
`R1_N25_PRG_Game.ec` décrit ce saut comme un jeu de distinction sur
les 25 sorties de bruit, sous la vraie loi `sigma=kg_expand(d).2` et
des coins frais. Son théorème instancie une hypothèse uniforme sur les
tests admissibles avec le test de mauvais bruit. L'appartenance de ce
test à la classe, ses budgets de temps et mémoire et la valeur de
`eps_N` restent explicitement à établir. Le test ne reçoit pas les
graines ; aucune propriété de SHAKE fixé n'est déduite du modèle.
`R1_N_Lazy_Eager.ec` définit séparément l'oracle `N` idéal sur les couples
`(graine de 32 octets, nonce u8)`. Son théorème audité identifie les
probabilités d'un distingueur admissible devant une table idéale remplie
à la demande et une fonction idéale totale. Le calendrier exact des 25
appels et sa projection vers le jeu de bruit sont des raccords distincts ;
ce théorème ne borne pas le jeu à SHAKE fixé.
`R1_N25_Lazy_Instance.ec` instancie maintenant ce pont pour les 25 appels
réels du calendrier R1 : douze sous `sigma`, treize sous les coins, avec
réemploi des adresses identiques. Le théorème égalise les représentations
paresseuse et totale de cet oracle idéal pour le test de bruit. La loi de
projection de la table totale vers `Ideal25` est maintenant établie ;
l'avantage du SHAKE fixé reste à établir séparément.
`R1_N25_Projection.ec` prouve en outre l'injectivité des nonces, la règle
exacte de réutilisation lorsque les graines coïncident et l'égalité de
probabilité entre les 25 appels à l'oracle paresseux et le jeu à fonction
idéale totale `N25Total`. Son audit est rejoué strictement. La projection
**conjointe** de `N25Total` vers les cinq tirages de `Ideal25` passe dans
`R1_N25_Ideal25_Final.ec` avec un audit d'import indépendant.
`R1_N25_Joint_List.ec` prouve maintenant que la projection d'une fonction
idéale totale sur toute liste d'adresses distinctes a exactement la loi
de tirages indépendants. Son audit est inclus dans le rejeu strict. La
preuve `R1_N25_Calendar_Law.ec` instancie ce résultat sur le calendrier
R1 de 12 et 13 appels et traite séparément le cas où les deux graines
coïncident. `R1_N25_Joint_Game.ec` identifie en plus la loi du test
`bad_eta` pour des graines fixées : 25 sorties indépendantes si elles
sont distinctes, 13 sorties avec les alias exacts si elles coïncident.
`R1_N25_DList_Packing.ec` prouve maintenant l'empaquetage des 25 tirages
en quatre vecteurs et un polynôme, ainsi que l'empaquetage des 13
tirages utiles au cas de collision. `R1_N25_Total_Ideal.ec` achève le
réordonnancement du tirage de table et la marginalisation des graines :
`N25Total` et la liste idéale conditionnelle ont exactement la même
probabilité d'événement. Son audit strict passe. `R1_N25_Typed_Bridge.ec`
relie cette liste à la loi booléenne de cinq tirages typés, ou de trois
tirages avec alias exacts lorsque les graines coïncident.
`R1_N25_Ideal25_Final.ec` relie cette loi au programme séquentiel
`Ideal25` et prouve l'égalité exacte de probabilité de son test `bad_eta`
avec `N25Total`, sans supposer la graine KG uniforme. La preuve stricte,
l'audit et la capsule indépendante passent ; SHAKE fixé reste séparé.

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

`R1_CBD_Bad_Transfer.ec` et son audit prouvent un autre morceau de ce
raccord : la loi d'un vecteur idéal de six bruits est l'image de six
blocs uniformes, et tout mauvais coefficient du bruit ainsi encodé
implique l'événement de queue entière signée. Le lecteur rationnel
épingle aussi ces sources. L'égalité des probabilités du **jeu entier**
à cinq tirages avec le jeu à 25 blocs et la borne MGF EasyCrypt ne sont
pas démontrées par ce module.
`R1_CBD_Bad_Probability.ec` ajoute l'inégalité probabiliste, dans le
jeu à 25 blocs indépendants, entre l'événement de mauvais bruit R1 et
la queue signée. Le passage du jeu indépendant d'origine à ces blocs
est traité ci-dessous ; le majorant numérique MGF reste distinct.
`R1_CBD_Bad_Five_Draw_Law.ec` ferme maintenant le premier de ces deux
raccords : le jeu complet de quatre vecteurs et un polynôme a exactement
la même probabilité de mauvais bruit que le jeu des 25 blocs indépendants.
Il compose cette égalité avec la queue signée et expose une prémisse
numérique `Pr[ByteBadSigned] ≤ delta` sans lui attribuer une valeur.
Le contrôle Python rationnel vérifie séparément le calcul de `δ_004` ;
la preuve EasyCrypt de l'inégalité MGF pour le jeu idéal est désormais
donnée par `R1_MGF_Ideal_Correction.ec`, sous la comparaison rationnelle
affichée et contrôlée en fractions exactes hors du système.
`R1_Bad_Union.ec` et `R1_Byte_Bad_Union.ec` prouvent maintenant que la
probabilité de cette queue signée est au plus 256 fois un majorant
valable pour chaque coefficient, sans supposer que les 256 événements
sont indépendants. L'audit strict relie bien cette inégalité au jeu
`ByteBadSigned`. La loi MGF d'un coefficient précis est maintenant prouvée
dans `R1_MGF_Ideal_Correction.ec` ; sa comparaison rationnelle reste une
prémisse explicite d'EasyCrypt, vérifiée indépendamment.
`R1_CBD_IID_BitGroups.ec` prouve que 192 octets uniformes donnent 1 536
bits indépendants, puis 256 groupes indépendants de six bits et 256
coefficients CBD(3) indépendants. Il fixe également l'ordre des bits
dans chaque octet. Son audit est rejoué strictement.
`R1_CBD_Sampler_Bridge.ec` relie ensuite cette liste au tableau
`Array192` utilisé par `R1_Seeded_Correction.dbytes192` et prouve la
loi jointe CBD(3) des 256 coefficients signés du modèle. La
factorisation MGF du coefficient de convolution est établie par les
certificats ultérieurs ; elle ne découle pas de ces deux théorèmes seuls.
`R1_MGF_Factor.ec` prouve maintenant la règle élémentaire de
factorisation de l'espérance pour deux tirages indépendants et celle de
la MGF de leur somme, sous intégrabilité explicite. La récurrence sur
une liste de `n` tirages indépendants à support fini est également
prouvée dans `R1_MGF_Recurrence.ec`, avec la finitude de CBD(3).
`R1_MGF_Abstract_3072.ec` en déduit la MGF exacte de la loi **abstraite**
de 3 072 produits indépendants de paires CBD(3), plus un tirage CBD(3).
Le lien avec le coefficient du jeu idéal R1 est ensuite prouvé dans
`R1_MGF_Five_Law.ec` et `R1_MGF_Ideal_Correction.ec`.
`R1_Convolution_Pairing.ec` prouve l'appariement déterministe des indices
de la convolution négacyclique. `R1_MGF_Pairing.ec` démontre que cette
permutation conserve la loi jointe des 256 coefficients CBD(3) du second
facteur pour un coefficient de sortie fixé. `R1_MGF_Markov.ec` fournit
la borne bilatérale à partir de moments signés sous sommabilité explicite.
Ces preuves ne donnent pas encore la loi des 3 072 produits dans le jeu
exact ni une valeur de queue pour ce coefficient.
`R1_MGF_Sign.ec` prouve que CBD(3) a des masses symétriques et que sa
loi est inchangée par négation ; les signes de la convolution peuvent
ainsi être traités sans changer cette loi marginale.
`R1_MGF_Zip.ec` prouve ensuite que les 256 produits non signés d'une
paire de polynômes CBD(3), pour un coefficient fixé, ont la loi jointe
de 256 produits indépendants. Le transport des signes, des douze
paires est démontré dans les lemmes suivants ; le jeu `ByteBadSigned`
reste à raccorder.
`R1_MGF_Product_Sign.ec` prouve que la loi d'un produit de deux CBD(3)
est elle-même inchangée par négation. `R1_MGF_Signed_List.ec` prouve que
le motif exact du coefficient négacyclique, un préfixe conservé suivi
d'un suffixe nié, conserve la loi jointe des 256 produits indépendants.
`R1_MGF_Signed_Conv.ec` établit l'identité déterministe de
`signed_conv` avec la somme de cette liste signée. Le transport de la
loi jointe jusqu'à cette somme est traité par les lemmes suivants.
`R1_MGF_Signed_Pair.ec` prouve maintenant que la liste des 256 produits
signés et réindexés d'une paire CBD(3) a exactement la loi jointe de
256 produits indépendants pour un coefficient fixé. Le passage des
listes aux tableaux et aux douze paires est traité ci-dessous.
`R1_MGF_Pair_Array.ec` établit le passage déterministe de cette liste
au tableau `Array256` de la convolution exacte, pour un coefficient fixé.
Avec le lemme précédent, la loi d'une seule paire de polynômes CBD idéaux
est ainsi raccordée à `signed_conv`.
`R1_MGF_Outer12.ec` compose maintenant douze paires idéales et le terme
CBD(3) additif indépendant. Son théorème strict et audité
`correct12_abstract_law` identifie exactement cette somme à
`dcorrect_abstract` pour un coefficient fixé. Le jeu `ByteBadSigned`
doit encore être raccordé en probabilité à cette somme ; la
borne numérique n'est donc pas encore établie pour ce jeu.
`R1_MGF_Byte25.ec` prouve que chaque bloc d'octets idéal donne la liste
de CBD(3) attendue et identifie, point par point, le calcul du bruit
sur 25 blocs avec celui sur leurs listes de coefficients.
`R1_Product5_Algebra.ec` et `R1_MGF_Byte25_Prob.ec` prouvent la loi
jointe des cinq tirages séquentiels et l'égalité, pour chaque coefficient,
de `ByteSignedArray` avec le calcul CBD(3) sur ces tirages. Le lien de ce
dernier calcul avec la loi `dcorrect12` est maintenant démontré pour
chaque coefficient dans le jeu idéal indépendant.
`R1_MGF_Byte25_Event.ec` étend cette égalité à tout événement booléen
sur un coefficient fixé. Sa capsule stricte et son audit passent ; la loi
reste celle des 25 blocs idéaux et ne qualifie pas SHAKE fixée.
`R1_MGF_Five_Law.ec` réindexe les quatre vecteurs CBD(3) dans l'ordre
exact du calcul R1 et prouve que le coefficient complet sur cinq tirages
a la loi `dcorrect_abstract`. Sa preuve, son audit d'import et sa capsule
indépendante passent. `R1_MGF_Ideal_Correction.ec` applique cette loi à
chaque coefficient, puis réunit les 256 événements. Son certificat strict
et audité donne la borne du mauvais événement idéal `BadAlone` sous
`z >= 1` et la comparaison rationnelle affichée.
`R1_MGF_Eval12.ec` établit en outre l'identité déterministe entre le
coefficient de bruit signé calculé par les tableaux R1 et la somme des
douze blocs de produits signés avec le terme additif. Son audit et sa
capsule stricte passent. Avec `R1_MGF_Five_Law.ec`, elle donne l'égalité
de probabilité par coefficient dans le jeu idéal indépendant.
`R1_MGF_Rational_Tail.ec` compose la MGF de la loi abstraite et Markov
bilatéral : `256 × Pr[|coefficient| > 1799] ≤ bound`, sous quatre égalités
de moments atomiques et une comparaison rationnelle affichées. Le lecteur
`check_rational_tail.py` recalcule ces prémisses en fractions exactes,
retrouve le certificat run-004 et vérifie `δ_004 < 2^-310`. La preuve
EasyCrypt et son audit passent strictement. Le contrôle arithmétique
Python ne démontre pas à lui seul la comparaison rationnelle dans EasyCrypt ;
le raccord par coefficient au jeu idéal R1 est maintenant prouvé.
`R1_MGF_Symmetric_Moment.ec` prouve que les moments de CBD(3) et de son
produit sont invariants sous `z ↦ 1/z`. Son corollaire n'exige donc que
les deux moments à `z` et la comparaison rationnelle explicite pour la
borne de queue abstraite. Un second corollaire remplace ces moments par
leurs expressions finies déjà prouvées : seule la comparaison rationnelle
reste alors en prémisse du théorème idéal. Le lecteur indépendant la
recalcule au paramètre retenu. Ce module de moments seul ne traite pas
la loi du jeu complet ; le raccord idéal est dans
`R1_MGF_Ideal_Correction.ec`. Les primitives fixées restent ouvertes.
`R1_MGF_Atomic_CBD.ec` prouve désormais dans EasyCrypt la formule finie
à sept termes du moment de `dcbd 3` pour tout `z`. L'évaluation numérique
spécialisée reste contrôlée par le calcul rationnel indépendant.
`R1_MGF_Atomic_Product.ec` applique Fubini sur les supports finis et
déplie le moment du produit de deux CBD(3) en une expression finie pour
tout `z`. Sa valeur spécialisée est vérifiée par le même lecteur exact.
`R1_Source_FO_Coeff_Certificate.ec` importe cette union dans le certificat
FO source complet. Son membre droit porte désormais
`(cap_Q+1) × (256×tail_coeff + 2^-256 + eps_N)` sous une seule prémisse
de queue par coefficient ; les autres termes et contrats FO sont conservés.
Son audit strict ne prouve toujours pas la valeur de `tail_coeff`.
`R1_Independent_Corr_Bad.ec` et son audit prouvent dans le jeu à
25 tirages CBD indépendants que l'échec de correction est majoré par
le seul événement de bruit. La loi de cet événement reste à raccorder
au certificat rationnel dans le jeu complet ; aucune probabilité pour
SHAKE fixé n'en résulte.

`R1_Arbitrary_KG_Ideal_Noise.ec` étend ce **jeu de couplage idéal** à une
loi arbitraire, éventuellement corrélée, de `(rho,sigma)` issue de KeyGen.
Avec des coins d'encapsulation uniformes indépendants, il prouve la
collision exacte `Pr[sigma=coins]=2^-256` et majore l'échec du jeu couplé
par celui du jeu à 25 bruits indépendants plus cette collision. Sa
preuve et son audit passent strictement. Le fichier ne construit pas
une table d'oracle N paresseux ni une garantie pour SHAKE fixé ; la
borne du jeu indépendant reste une prémisse explicite.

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
les masquer. Cette identité **ne borne pas** une probabilité d'échec.
Les sources ci-dessous traitent séparément le seuil de décodage et le
bruit signé ; la loi des graines, les fonctions SHA3/SHAKE fixées et le
binaire Rust restent à établir. **C01 concret reste ouvert.**

`R1_Decode_Safety.ec` ajoute une fenêtre de décodage **déterministe** :
pour tout message de 32 octets et tout polynôme d'erreur, si ses 256
coefficients centrés sont compris entre `−1919` et `1919`, le décodage
de `message_poly(m)+err` rend exactement `m`. La preuve EasyCrypt a
passé 82/82 obligations et son audit d'import séparé 6/6 ; le rejeu
public recompile les deux sources et conserve les journaux. Ce lemme
seul ne démontre pas que le bruit `noise_eta+compression_delta` satisfait
la fenêtre avec une probabilité donnée. Les sources suivantes traitent
le pont déterministe ; la loi des graines reste distincte.

`R1_Signed_Noise_Bridge.ec` et `R1_Compression_Delta.ec` relient les
coefficients du bruit signé au polynôme d'anneau sous une congruence
explicite, identifient le résidu exact de compression et prouvent qu'un
bruit entier dans `[-1799,1799]` est décodé correctement malgré le
résidu dans `[-120,120]`. La congruence avec la convolution entière des
tirages CBD(3) est maintenant prouvée par
`R1_Convolution_Base.ec`, `R1_Convolution_Noise.ec` et
`R1_Convolution_CBD.ec`, avec un audit d'import séparé. Pour chacun
des 256 coefficients, le bruit du modèle R1 et la convolution signée
issue des 25 blocs de 192 octets sont congrus modulo 7681. Cette
égalité pointwise ne donne pas encore la probabilité d'une sortie
SHAKE fixée.

`R1_Arbitrary_Key_Noise.ec` donne une identité de déchiffrement pour
**toute** paire de clés sérialisée, sans prémisse de génération honnête.
`R1_Arbitrary_Noise_Bound.ec` démontre alors pour toute paire, tous
coins et tout message qu'un échec implique un événement de bruit qui
ne dépend pas du message. `R1_Honest_Keypair_Noise.ec` spécialise cet
événement aux clés produites par `kg_total` et retrouve exactement les
polynômes des rôles et nonces R1. Les preuves et leurs audits sont
rejouables. `R1_Bad_Noise_Exists.ec` met l'événement sous sa forme
exacte : il existe un coefficient centré de valeur au plus `−1800` ou
au moins `1800`. Ces résultats ne fournissent encore ni la loi probabiliste de
`noise_poly` ni une borne pour SHAKE fixée. **C01 concret reste ouvert.**

`R1_Ideal_N_Bad_Law.ec` relie cet événement au jeu de bruit seul :
`kg_expand(d)` peut produire n'importe quelle paire corrélée
`(rho,sigma)`, et les coins de chiffrement restent uniformes et
indépendants. Dans son **couplage abstrait** de 25 sorties CBD idéales,
la probabilité de l'événement seedé est au plus celle du jeu entièrement
indépendant plus `2^-256`. L'audit d'import contrôle cette implication.
Le théorème n'instancie ni une table N paresseuse, ni la loi des sorties
SHAKE fixées, ni la fraction `δ_004` dans EasyCrypt.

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

Les fonctions d'expansion et d'échantillonnage, le hachage de la clé publique et le rejet restent **déclarés**. Les nouveaux modules `R1_ByteCodec.ec`, `R1_RingCodec.ec`, `R1_VectorCodec.ec`, `R1_Quantize.ec`, `R1_PolyCompression.ec`, `R1_MessageCodec.ec`, `R1_PKE_Codec_Semantics.ec` et `R1_FO_Codec_Adapter.ec` définissent les codecs mathématiques, leurs allers-retours et le résidu de compression. Ils n'établissent ni le transfert probabiliste des graines, ni la conformité du code Rust ou du binaire. Il manque encore le raccord complet de l'échantillonnage, une borne de correction pour les sorties effectives et les avantages CPA/COR au budget induit. Le modèle QROM et les fonctions fixées ne sont pas couverts par ce lot.

`R1_Hash_PKE_Clone.ec` instancie maintenant le théorème CPA du PKE à
matrice issue d'une graine sur le rang 6, l'anneau R1, la loi idéale
CBD(3) et les codecs R1. Il démontre les égalités point par point de
`kg`, `enc` et `dec` avec le PKE algébrique R1. Son audit imprime le
théorème et les trois égalités. La borne conserve séparément deux
avantages de réseau et deux avantages d'expansion des graines, sans
leur attribuer de valeur. `R1_CPA_Cross_Clone.ec` démontre l'équivalence
du jeu CPA générique de l'adaptateur FO R1 avec celui de ce clone,
puis y transporte la borne à quatre termes. Son audit est rejoué
strictement. Les coûts complets des deux adversaires CPA induits par
le certificat CCA restent à établir ; les interfaces
`kg_expand`, `uniform_poly` et `noise_poly` ne sont toujours pas les
fonctions SHA3/SHAKE fixées dans cette preuve.
`R1_CPA_FO_Instantiate.ec` applique ensuite la borne à quatre termes
aux deux adversaires CPA induits par la borne CCA classique source. Son théorème
`source_fo_full_hash_bound` conserve tous les autres termes FO et
remplace les deux biais CPA par huit différences explicites, chacune
avec le facteur 2 hérité de FO. Les quatre procédures `choose/guess`
doivent terminer et les restrictions de module Hash PKE sont écrites
dans l'énoncé. Aucune des huit différences n'a de valeur numérique
établie ici.
`R1_CPA_FO_Coeff_Instantiate.ec` combine ces huit différences avec le
certificat de correction par coefficient. Une unique borne CCA
classique conditionnelle conserve
`(cap_Q+1)×(256×tail_coeff+eps_msg+eps_N)` et les autres termes FO.
Les prémisses de queue, d'admissibilité, de terminaison et de coûts
restent visibles ; aucune valeur concrète de sécurité n'en découle.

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
