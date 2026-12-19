import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Teorema #1370 del Índice Maestro de MILO (`reduccion_Fermat_generalizado_Frey_SC10`) — Extracto Formal Puro

Fuente original en MILO:
`FORMAL_N3/ViaC_FreyModular_y_CierreParidadSC10_8_103.lean` (líneas 509–549, Sección 8.103).

Enunciado:
Si un entero `ℓ` divide simultáneamente a `kp + 2 * ep`, `b` y `c` (`kp + 2 * ep = ℓ * u`,
`b = ℓ * v`, `c = ℓ * w`), con `W = r^(2c)`, `C0 = p^(kp + 2*ep) * q^(2b)` y
`b2^2 + W^2 = C0`, entonces al definir `X0 = p^u * q^(2v)` y `Y0 = r^(4w)`:
1. `b2^2 + Y0^ℓ = X0^ℓ`,
2. `-64 * C0^2 * W^2 = -64 * (X0^2 * Y0)^ℓ`,
3. si `ℓ = 3`, entonces `b2^2 + (r^(2w))^6 = X0^3`.
-/

namespace MILO.Teorema1370

/-- **Teorema #1370 de MILO (`reduccion_Fermat_generalizado_Frey_SC10`):**
    colapso exacto a la ecuación ternaria `(ℓ, ℓ, 2)`, factorización `ℓ`-ésima del discriminante
    cúbico asociado y especialización `(3, 6, 2)` para `ℓ = 3`. -/
theorem reduccion_Fermat_generalizado_Frey_SC10
    {p q r kp ep b c ℓ u v w : ℕ} {b2 W C0 : ℤ}
    (hu : kp + 2 * ep = ℓ * u) (hv : b = ℓ * v) (hw : c = ℓ * w)
    (hW : W = (r : ℤ) ^ (2 * c))
    (hC0 : C0 = (p : ℤ) ^ (kp + 2 * ep) * (q : ℤ) ^ (2 * b))
    (hTerna : b2 ^ 2 + W ^ 2 = C0) :
    let X0 : ℤ := (p : ℤ) ^ u * (q : ℤ) ^ (2 * v)
    let Y0 : ℤ := (r : ℤ) ^ (4 * w)
    b2 ^ 2 + Y0 ^ ℓ = X0 ^ ℓ ∧
    -64 * C0 ^ 2 * W ^ 2 = -64 * (X0 ^ 2 * Y0) ^ ℓ ∧
    (ℓ = 3 → b2 ^ 2 + ((r : ℤ) ^ (2 * w)) ^ 6 = X0 ^ 3) := by
  have hC0_pow : C0 = ((p : ℤ) ^ u * (q : ℤ) ^ (2 * v)) ^ ℓ := by
    rw [hC0, hu, hv]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h1 : u * ℓ = ℓ * u := by ring
    have h2 : 2 * v * ℓ = 2 * (ℓ * v) := by ring
    rw [h1, h2]
  have hW2_pow : W ^ 2 = ((r : ℤ) ^ (4 * w)) ^ ℓ := by
    rw [hW, hw, ← pow_mul, ← pow_mul]
    have h3 : 2 * (ℓ * w) * 2 = 4 * w * ℓ := by ring
    rw [h3]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hC0_pow, ← hW2_pow]
    exact hTerna
  · rw [hC0_pow, hW2_pow]
    set X0 : ℤ := (p : ℤ) ^ u * (q : ℤ) ^ (2 * v)
    set Y0 : ℤ := (r : ℤ) ^ (4 * w)
    have hsq : (X0 ^ ℓ) ^ 2 = (X0 ^ 2) ^ ℓ := by
      rw [← pow_mul, ← pow_mul, mul_comm ℓ 2]
    calc
      -64 * (X0 ^ ℓ) ^ 2 * Y0 ^ ℓ = -64 * (X0 ^ 2) ^ ℓ * Y0 ^ ℓ := by rw [hsq]
      _ = -64 * ((X0 ^ 2) ^ ℓ * Y0 ^ ℓ) := by ring
      _ = -64 * (X0 ^ 2 * Y0) ^ ℓ := by rw [← mul_pow]
  · intro hℓ3
    rw [hℓ3] at hC0_pow hW2_pow
    have h6 : ((r : ℤ) ^ (2 * w)) ^ 6 = ((r : ℤ) ^ (4 * w)) ^ 3 := by
      rw [← pow_mul, ← pow_mul]
      have : 2 * w * 6 = 4 * w * 3 := by ring
      rw [this]
    rw [h6, ← hW2_pow, ← hC0_pow]
    exact hTerna

#print axioms reduccion_Fermat_generalizado_Frey_SC10

end MILO.Teorema1370
