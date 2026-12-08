# Companion de formalización de *Conos semidefinidos positivos dispersos y politopos de emparejamientos*

**Juan Pablo Traverso Gianini · Paper II · Borrador de investigación 0.4 · 8 de diciembre de 2026**

## 1. Correspondencia entre el manuscrito y los enunciados formales

Los vértices forman un tipo finito $V$. Cada arista no orientada es un elemento del conjunto de aristas del grafo simple $G$, de modo que los vectores de pesos tienen una coordenada por arista. En Lean, la matriz $A$ representa la corrección $Y$ del artículo. Las hipótesis son la simetría hermítica sobre los reales, la condición semidefinida positiva de $I+A$ y la condición de soporte `Supported G A`. Esta última anula la diagonal y permite valores nulos sobre cualquier arista. El subtipo que indexa cada bloque principal admite también el conjunto vacío. [Manuscrito en español](../manuscript/paper-ii-es.md)

**Teorema 1.1.** La prueba parte de dos desigualdades escalares, una por cada signo del autovalor. Al sumar se cancelan los momentos primero y tercero. En cada bloque principal de orden impar, la cota de traza resultante cuenta las dos orientaciones de cada arista interna. La cota de grado se obtiene evaluando una forma cuadrática en un vector construido a partir de una fila. Así, el vector de cuadrados de las entradas sobre las aristas pertenece al politopo de emparejamientos. Para la inclusión inversa, la matriz de adyacencia de cada emparejamiento realiza su vector de incidencia como vector de cuadrados. El desarrollo importa el teorema histórico `MatchingPolytope.edmonds_matching_polytope` para identificar la envolvente de los vectores de incidencia con el conjunto definido por las desigualdades lineales. [Fuente del teorema de Edmonds](https://github.com/jtraverso/edmonds-matching-polytope/tree/6198b8314ac88a5638120fcf15d5b58c024caaab)

**Lema 2.1 y Proposición 3.1.** Los recuentos de autovalores estrictamente positivos y estrictamente negativos incluyen sus multiplicidades. En el caso de igualdad en la cota de inercia, cada autovalor anula su término de holgura y el espectro queda contenido en $\{-1,0,1\}$. Si un bloque impar de orden $2k+1$ satura su desigualdad, la traza nula iguala las multiplicidades positiva y negativa. El segundo momento fija su valor común en $k$. Queda un solo autovalor nulo. Al sumar la identidad, los autovalores pasan a ser $0,1,2$ con multiplicidades $k,1,k$, respectivamente. El rango del bloque desplazado es $k+1$. La sección 2 identifica los pasos del argumento que tienen una declaración auditada.

**Corolario 5.1 y Teorema 5.2.** Un mismo emparejamiento alcanza el máximo del funcional lineal en el politopo y en la imagen cuadrática PSD, incluso si algunos pesos son negativos. Los pesos unitarios y el doble conteo de las aristas convierten el cuadrado de la norma de Frobenius en el doble de la cardinalidad de un emparejamiento máximo en el óptimo. Para $r\ge2$, elevar a la potencia correspondiente disminuye o conserva cada coordenada cuadrática en $[0,1]$ y fija los vectores de incidencia. Por debajo de dos, dos aristas adyacentes permiten construir una corrección cuyas coordenadas, una vez elevada cada entrada absoluta a $r$, violan la desigualdad de grado del vértice común. Con grado máximo a lo sumo uno, los bloques de dos por dos realizan de forma independiente el cubo completo de las aristas.

**Teorema 5.3 y Corolario 6.1.** En una estrella, la imagen cuadrática es un símplex. En un camino de cuatro vértices distintos, el punto medio de dos emparejamientos carece de realización cuadrática. La obstrucción vale incluso si el camino tiene una cuerda, porque las demás coordenadas del punto medio se anulan. La cota adaptativa de la sección 6 combina el máximo de Frobenius con Cauchy–Schwarz y la fórmula dual del Paper I. Los dos desarrollos Lean tienen versiones de sus dependencias fijadas por separado.

## 2. Verificación e índice de declaraciones

El índice registra 72 declaraciones distintas de la ejecución satisfactoria en el commit `94dd85abf873f58861bb0ab5bd24a83079c7a149`. El entorno combina Lean 4.35.0-rc3 con la revisión de mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. Exactamente 71 declaraciones usan los tres axiomas de extensionalidad proposicional, elección clásica y corrección de cocientes. La prueba de que la estrella de dos hojas está libre de triángulos utiliza únicamente `propext` y `Quot.sound`. [Fuentes](https://github.com/jtraverso/edmonds-matching-polytope/tree/94dd85abf873f58861bb0ab5bd24a83079c7a149) · [Compilación y auditoría](https://github.com/jtraverso/edmonds-matching-polytope/actions/runs/48160615956) · [Transcripción exacta](../verification/axiom-audit-72.txt)

La auditoría abarca las dos direcciones del Teorema 1.1, la cota de inercia y su caso de igualdad en el Lema 2.1, así como el espectro, la identidad cúbica y el rango del bloque desplazado en la Proposición 3.1. Incluye la obtención del óptimo ponderado, el máximo de Frobenius, la clasificación de todos los exponentes positivos (Teorema 5.2) y la caracterización de la imagen cuadrática (Teorema 5.3). El enunciado formal del Teorema 5.3 utiliza la condición local equivalente de que cada arista tenga un extremo de grado a lo sumo uno. Para el Corolario 6.1, las declaraciones auditadas acotan la suma ordenada de valores absolutos por $2\sqrt{m\nu(G)}$. La identificación de su máximo con el presupuesto adaptativo utiliza la fórmula dual del Paper I, como se explica en la sección 6 del manuscrito.

Todos los nombres pertenecen al espacio `PSDEdmonds`. Bajo cada módulo, la lista de axiomas impresa corresponde a cada declaración del grupo.

### PSDMoments

Axiomas `[propext, Classical.choice, Quot.sound]`.

`square_le_positive_indicator`, `square_le_negative_indicator`, `moment_square_bound`.

### PSDMatrix

Axiomas `[propext, Classical.choice, Quot.sound]`.

`trace_pow_eq_sum_eigenvalues`, `eigenvalue_ge_neg_one`, `trace_square_bound`, `trace_cube_zero_of_triple_zero`, `trace_square_eq_entry_square`, `entry_square_bound`, `row_square_bound`, `principal_entry_square_bound`.

### PSDEdmonds

Axiomas `[propext, Classical.choice, Quot.sound]`.

`supported_triple_zero`, `edgeSquare_pair`, `edgeSquare_nonneg`, `row_eq_inner_cut`, `row_eq_cut`, `double_inner_edges`, `squares_mem_matchingPolytope`, `convex_psdSquares_subset`, `psd_one_add_of_row_sum_le_one`, `matchingVectors_subset_psdSquares`, `psdSquares_convexHull_eq_matchingPolytope`.

### PSDConsequences

Axiomas `[propext, Classical.choice, Quot.sound]`.

`triangle_binary_witness`, `triangle_obstruction`, `psdSquares_convexHull_eq_iff`, `weightValue_smul_add`, `matching_optimizer_is_psd_optimizer`, `matchingVectors_finite`, `exists_common_weighted_optimizer`.

### PSDPowers

Axiomas `[propext, Classical.choice, Quot.sound]`.

`matchingPolytope_downward`, `matchingPolytope_coordinate_le_one`, `matchingVectors_binary`, `square_rpow_eq_abs_rpow`, `binary_fixed_by_power`, `matchingVectors_subset_powerVectors`, `powerVectors_subset_matchingPolytope`, `power_convexHull_eq_matchingPolytope`, `power_convexHull_eq_iff`, `half_power_mass_gt_one`.

### PSDSharpness

Axiomas `[propext, Quot.sound]`.

`twoLeafStar_noTriangle`.

Axiomas `[propext, Classical.choice, Quot.sound]`.

`twoLeafStar_power_obstruction`, `power_threshold_uniform`.

### PSDFrobenius

Axiomas `[propext, Classical.choice, Quot.sound]`.

`trace_square_eq_twice_edge_square`, `sum_incidence_eq_card`, `exists_matching_trace_optimizer`.

### PSDInertia

Axiomas `[propext, Classical.choice, Quot.sound]`.

`positiveCount_cast`, `negativeCount_cast`, `moment_square_bound_inertia`, `positive_slack_zero_iff`, `negative_slack_zero_iff`, `moment_square_eq_inertia_iff`.

### PSDBlossom

Axiomas `[propext, Classical.choice, Quot.sound]`.

`odd_moment_saturation`, `cube_eq_self_of_trinary_spectrum`, `saturated_blossom_cube_eq`, `blossom_saturation_iff_spectrum`.

### PSDClassification

Axiomas `[propext, Classical.choice, Quot.sound]`.

`all_edges_matchingVector_of_degree_le_one`, `embedded_two_leaf_power_obstruction`, `power_convexHull_eq_iff_degree`, `power_convexHull_classification`.

### PSDStarSufficiency

Axiomas `[propext, Classical.choice, Quot.sound]`.

`noTriangle_of_leaf_endpoint`, `psd_one_add_of_leaf_endpoint`, `psdSquares_eq_of_leaf_endpoint`.

### PSDRawPath

Axiomas `[propext, Classical.choice, Quot.sound]`.

`saturated_row_mulVec`, `embedded_three_edge_path_obstruction`.

### PSDStarClassification

Axiomas `[propext, Classical.choice, Quot.sound]`.

`leaf_endpoint_of_psdSquares_eq`, `psdSquares_eq_iff_leaf_endpoint`.

### PSDDegreeOne

Axiomas `[propext, Classical.choice, Quot.sound]`.

`matchingPolytope_eq_unitCube_of_degree_le_one`, `powerVectors_eq_unitCube_of_degree_le_one`.

### PSDBlossomRank

Axiomas `[propext, Classical.choice, Quot.sound]`.

`rank_one_add_of_trinary_spectrum`, `saturated_blossom_shifted_rank`.

### PSDAdaptiveBound

Axiomas `[propext, Classical.choice, Quot.sound]`.

`sum_abs_eq_twice_edge_abs`, `exists_matching_entrywise_bound`.

## 3. Reproducción de los cálculos

Con la versión de Lean indicada, ejecútense los siguientes comandos desde la raíz del repositorio en la revisión auditada. El primero descarga las dependencias compiladas de mathlib. El segundo compila los módulos importados. El último ejecuta Lean sobre el archivo de auditoría e imprime las dependencias axiomáticas de las declaraciones consultadas.

```sh
lake exe cache get
lake build MatchingPolytope.PSDAudit
lake env lean MatchingPolytope/PSDAudit.lean
```

Un script de Python comprueba las cuatro identidades cúbicas con aritmética racional, enumera los 1.100 grafos etiquetados de órdenes cero a cinco y comprueba 289 puntos racionales en la sección del camino de cuatro vértices de la figura. Entre los grafos enumerados, 440 están libres de triángulos, 148 son bosques de estrellas y 44 tienen grado máximo a lo sumo uno. En el punto medio de la figura 1, el determinante de $I+Y$ es $-1/4$ para cualquier elección de signos. Estos cálculos finitos ilustran la diferencia entre las clases de grafos y proporcionan casos de prueba exactos para la figura. [Script](../verification/check_examples.py) · [Salida](../verification/examples.txt)
