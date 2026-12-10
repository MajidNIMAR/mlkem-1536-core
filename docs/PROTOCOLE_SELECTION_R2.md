# Protocole de sélection R2 — campagne bornée du 10 décembre 2026

Ce protocole est figé **avant** l'acquisition des nouveaux résultats.
Le moteur R1 actuel reste expérimental et inchangé. La campagne choisit
des profils à étudier, pas une sécurité certifiée ni un R2 prêt à livrer.

## Population et témoins

Tous les profils ont un degré polynomial de 256. La comparaison comporte
le témoin publié ML-KEM-1024 (rang 4), le profil R1 actuel (rang 6), le
profil initial P0 rejeté sur la correction et les candidats rang 6
suivants. `u exact` signifie l'absence de compression de ce vecteur.

| ID | Rang | q | Bruit CBD | u | v | Rôle |
| --- | ---: | ---: | ---: | --- | --- | --- |
| ML-KEM-1024 | 4 | 3329 | 2 | 11 bits | 5 bits | Témoin externe |
| P0 | 6 | 3329 | 2 | 11 bits | 5 bits | Contrôle de correction négatif |
| R1 | 6 | 7681 | 3 | exact, 13 bits | 5 bits | Moteur courant |
| A | 6 | 7681 | 4 | exact, 13 bits | 5 bits | Candidat |
| A6 | 6 | 7681 | 4 | exact, 13 bits | 6 bits | Même base dure que A |
| B | 6 | 7681 | 5 | exact, 13 bits | 6 bits | Candidat |
| C | 6 | 12289 | 4 | exact, 14 bits | 5 bits | Candidat |
| NY | 6 | 13313 | 1 | exact, 14 bits | exact, 14 bits | Contrôle à correction universelle ; deux chiffrés si Naor–Yung |

La grille est close pour cette campagne. Une nouvelle famille de paramètres
exigera un autre protocole, daté avant son calcul. Le chiffrement exact
et les distributions de chaque ligne doivent être précisés dans les
entrées du banc ; une matrice réellement uniforme et une matrice obtenue
par SHAKE fixé ne sont pas interchangeables.

## Portes et conventions

1. **Correction C05.** Le critère de comparaison est une borne sur
   l'échec honnête total des 256 coefficients d'au plus `2^-174,8`, avec
   compression incluse et hypothèses écrites. Une borne supérieure au-dessus
   du seuil ne prouve pas l'échec réel : la ligne reste `INCOMPLETE` sans
   borne inférieure ou mesure suffisante. Le résultat sous CBD indépendant
   ne se transfère pas automatiquement au SHAKE fixé du moteur.
2. **Résistance modélisée C02/C06.** Même version d'estimateur, même famille,
   même modèle de coût, même budget d'échantillons, même convention de
   succès et même traitement de mémoire pour chaque comparaison avec
   ML-KEM-1024 et R1. Les budgets `m=256k` de clé et `m=256(k+1)` étendu
   sont séparés ; les lignes étendues ne sont pas déclarées échantillons
   indépendants du KEM exécuté. Les sorties heuristiques ne sont pas des
   bornes inférieures de sécurité. Un coût modélisé inférieur dans une
   paire comparable empêche de revendiquer une amélioration dans ce modèle.
3. **Ressources et construction.** Relever les tailles des clés et du
   chiffré, l'objectif d'une encapsulation unique, la loi des graines,
   les hypothèses de preuve et les coûts absents. Aucune moyenne favorable
   ne compense une porte échouée. Une mémoire non plafonnée est un modèle
   explicite, pas une vérification sous mémoire bornée.

Les verdicts autorisés sont `REJECTED_IN_MODEL`, `PROMISING_CONDITIONAL`
et `INCOMPLETE`. `PROMISING_CONDITIONAL` signifie seulement que les portes
évaluées n'ont pas éliminé le profil ; il ne signifie ni IND-CCA du KEM,
ni fermeture de C01, ni choix définitif de R2. Les erreurs, délais et
méthodes non couverts sont consignés comme résultats incomplets, jamais
interprétés favorablement.

## Livrables de la campagne

Un programme et des entrées rejouables, les empreintes des sources et de
l'outil, les certificats de correction, les coûts appariés disponibles,
un tableau de décision et une contre-lecture. Les détails de calcul sont
conservés localement dans `artifacts/retained/`; le rapport et le journal
publient la décision et ses limites sans exposer de détails sensibles.

Références : [cahier des charges](../CAHIER_DES_CHARGES_KEM_1536.md),
[FIPS 203](https://csrc.nist.gov/pubs/fips/203/final),
[documentation de l'estimateur](https://github.com/malb/lattice-estimator/blob/main/README.rst).
