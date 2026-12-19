# Teorema #1370 de MILO — Reducción Exacta a Ecuaciones Ternarias $(\ell, \ell, 2)$ y $(3, 6, 2)$ en la Rama `#10 SC` (`reduccion_Fermat_generalizado_Frey_SC10`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)  
**Fecha / Date:** 18 de diciembre de 2026  
**Fuente en MILO / MILO Source:** `FORMAL_N3/ViaC_FreyModular_y_CierreParidadSC10_8_103.lean` (L509–L549, Sección 8.103)  
**Verificación formal / Formal Verification:** Lean `4.36.0` + Mathlib (`EXIT_CODE = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar)

---

## Español

### Enunciado del Teorema #1370 (`reduccion_Fermat_generalizado_Frey_SC10`)
Dadas las relaciones de la rama `#10 SC` en centros triprimos $N_3$:
$$k_p + 2 e_p = \ell u, \qquad b = \ell v, \qquad c = \ell w, \qquad W = r^{2c}, \qquad C_0 = p^{k_p + 2 e_p} q^{2b}, \qquad b_2^2 + W^2 = C_0,$$
al definir $X_0 = p^u q^{2v}$ e $Y_0 = r^{4w}$, el **Teorema #1370 de MILO** demuestra simultáneamente:
1. $b_2^2 + Y_0^\ell = X_0^\ell$;
2. $-64 C_0^2 W^2 = -64 (X_0^2 Y_0)^\ell$;
3. si $\ell = 3$, entonces $b_2^2 + (r^{2w})^6 = X_0^3$.

### Motores estructurales incluidos
1. **Puente de invariantes de la curva cúbica asociada $E_{\mathrm{SC10}} : Y^2 = X^3 + 2 b_2 X^2 + C_0 X$:** $c_4 = 16(C_0 - 4 W^2)$, $c_6 = 64 b_2(C_0 + 8 W^2)$ y cancelación exacta de $b_2$ en $c_4^3 - c_6^2 = 1728 \cdot (-64 C_0^2 W^2)$.
2. **Factorización prima del discriminante y coprimalidad:** $\gcd(X_0, Y_0) = 1$ bajo $\gcd(p, r) = \gcd(q, r) = 1$, y $(X_0^2 Y_0)^\ell = p^{2u\ell} q^{4v\ell} r^{4w\ell}$.
3. **Transformación racional en $\ell = 3$:** $(b_2 / Y_1^3)^2 = (X_0 / Y_1^2)^3 - 1$ sobre $\mathbb{Q}$ con $Y_1 = r^{2w} \ne 0$.
4. **Necesidad de la divisibilidad común:** testigo primitivo exacto $36\,682^2 + 29^4 = 5 \cdot 16\,409^2$ ($2 \mid 36\,682$, $29 \nmid 36\,682$) y prueba $\forall k \in \mathbb{Z},\; k^3 \ne 5$.
5. **Testigos numéricos exactos:** verificación exacta de invariantes $(c_4, c_6, \Delta)$ en SymPy y Lean 4, más `teorema_1370_maestro`.

### Delimitación honesta del alcance
Este paquete certifica de forma incondicional el Teorema `#1370` y sus cinco motores estructurales. Permanecen abiertos el caso $\gcd(k_p + 2 e_p, b, c) = 1$, el cierre global de Nivel 3 ($N_3$), el problema $8/9$ positivo, un segundo $7/9$ distinto de `AB1` y el problema general $9/9$ estrictamente positivo ($\omega(E) \ge 4$).

---

## English

### Statement of MILO Theorem #1370 (`reduccion_Fermat_generalizado_Frey_SC10`)
Given the `#10 SC` branch relations for triprime centers $N_3$:
$$k_p + 2 e_p = \ell u, \qquad b = \ell v, \qquad c = \ell w, \qquad W = r^{2c}, \qquad C_0 = p^{k_p + 2 e_p} q^{2b}, \qquad b_2^2 + W^2 = C_0,$$
setting $X_0 = p^u q^{2v}$ and $Y_0 = r^{4w}$, **MILO Theorem #1370** simultaneously establishes:
1. $b_2^2 + Y_0^\ell = X_0^\ell$;
2. $-64 C_0^2 W^2 = -64 (X_0^2 Y_0)^\ell$;
3. if $\ell = 3$, then $b_2^2 + (r^{2w})^6 = X_0^3$.

### Included Structural Engines
1. **Cubic curve invariant bridge for $E_{\mathrm{SC10}} : Y^2 = X^3 + 2 b_2 X^2 + C_0 X$:** exact identities for $c_4, c_6$ and exact cancellation of $b_2$ in $c_4^3 - c_6^2 = 1728 \cdot (-64 C_0^2 W^2)$.
2. **Discriminant prime factorization and coprimality:** $\gcd(X_0, Y_0) = 1$ and $(X_0^2 Y_0)^\ell = p^{2u\ell} q^{4v\ell} r^{4w\ell}$.
3. **Rational transformation for $\ell = 3$:** $(b_2 / Y_1^3)^2 = (X_0 / Y_1^2)^3 - 1$ over $\mathbb{Q}$.
4. **Necessity of common divisibility:** primitive witness $36\,682^2 + 29^4 = 5 \cdot 16\,409^2$ and proof $\forall k \in \mathbb{Z},\; k^3 \ne 5$.
5. **Exact arithmetic witnesses:** SymPy and Lean 4 verification of $(c_4, c_6, \Delta)$ triples plus `teorema_1370_maestro`.

### Honest Scope
This package unconditionally certifies Theorem `#1370` and its five structural engines. The $\gcd(k_p + 2 e_p, b, c) = 1$ regime, global closure of Level 3 ($N_3$), the positive $8/9$ problem, a second $7/9$ distinct from `AB1`, and the general strictly positive $9/9$ problem ($\omega(E) \ge 4$) remain open.

---

## Contenido del paquete (12 archivos exactos)

1. `Articulo_Cientifico_Teorema_1370.pdf` y `Articulo_Cientifico_Teorema_1370.tex`
2. `Demostracion_Completa_Teorema_1370.pdf` y `Demostracion_Completa_Teorema_1370.tex`
3. `README.md`
4. `Teorema1370ReduccionTernariaSC10.lean` (extracto puro del Teorema `#1370`)
5. `Teorema1370ReduccionTernariaSC10Verificado.lean` (verificación completa con 5 motores y Teorema Maestro)
6. `VERIFICACION_FINAL_LEAN.txt` y `verificacion_lean_registro.txt`
7. `lakefile.lean`, `lake-manifest.json` y `lean-toolchain`
