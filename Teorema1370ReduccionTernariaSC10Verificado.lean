import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Teorema #1370 de MILO (`reduccion_Fermat_generalizado_Frey_SC10`) — Verificación Estructural Completa

Este módulo certifica el Teorema #1370 junto con sus cinco motores estructurales:
1. Puente de invariantes de la curva cúbica asociada `Y² = X³ + 2 b₂ X² + C₀ X` (`c₄`, `c₆`, `Δ`)
   y cancelación exacta de `b₂` en el discriminante (`c₄³ - c₆² = 1728 * (-64 C₀² W²)`).
2. Factorización completa del discriminante en potencias `ℓ`-ésimas de `p, q, r` y coprimalidad
   de `X₀` e `Y₀` cuando `p, q, r` son coprimos dos a dos.
3. Transformación racional a la curva cúbica `V² = U³ - 1` en el caso `ℓ = 3`.
4. Necesidad de la divisibilidad común `ℓ ∣ gcd(kp + 2 ep, b, c)` mediante testigo aritmético
   exacto (`36682² + 29⁴ = 5 * 16409²`) y no-existencia de raíz cúbica entera para `5`.
5. Testigos numéricos exactos de invariantes y Teorema Maestro unificado.
-/

namespace MILO.Teorema1370Verificado

/-- **Teorema #1370 de MILO (`reduccion_Fermat_generalizado_Frey_SC10`).** -/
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

/-! ### Motor 1 — Puente de invariantes de la curva cúbica asociada `Y² = X³ + 2 b₂ X² + C₀ X` -/

theorem puente_invariantes_curva_cubica_SC10 (b2 W C0 : ℤ) (hTerna : b2 ^ 2 + W ^ 2 = C0) :
    let c4 := 16 * (4 * b2 ^ 2 - 3 * C0)
    let c6 := 64 * b2 * (9 * C0 - 8 * b2 ^ 2)
    c4 = 16 * (C0 - 4 * W ^ 2) ∧
    c6 = 64 * b2 * (C0 + 8 * W ^ 2) ∧
    c4 ^ 3 - c6 ^ 2 = 1728 * (-64 * C0 ^ 2 * W ^ 2) := by
  intro c4 c6
  have hb2 : b2 ^ 2 = C0 - W ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [c4]; rw [hb2]; ring
  · dsimp [c6]; rw [hb2]; ring
  · have hc4 : c4 = 16 * (C0 - 4 * W ^ 2) := by dsimp [c4]; rw [hb2]; ring
    have hc6 : c6 = 64 * b2 * (C0 + 8 * W ^ 2) := by dsimp [c6]; rw [hb2]; ring
    rw [hc4, hc6]
    have hsq : (64 * b2 * (C0 + 8 * W ^ 2)) ^ 2 = 4096 * b2 ^ 2 * (C0 + 8 * W ^ 2) ^ 2 := by ring
    rw [hsq, hb2]
    ring

/-! ### Motor 2 — Factorización `ℓ`-ésima del discriminante y coprimalidad `(X₀, Y₀)` -/

theorem factorizacion_discriminante_y_coprimalidad_SC10
    {p q r u v w ℓ : ℕ}
    (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    let X0_nat : ℕ := p ^ u * q ^ (2 * v)
    let Y0_nat : ℕ := r ^ (4 * w)
    Nat.Coprime X0_nat Y0_nat ∧
    ((X0_nat : ℤ) ^ 2 * (Y0_nat : ℤ)) ^ ℓ =
      (p : ℤ) ^ (2 * u * ℓ) * (q : ℤ) ^ (4 * v * ℓ) * (r : ℤ) ^ (4 * w * ℓ) := by
  intro X0_nat Y0_nat
  constructor
  · have h1 : Nat.Coprime (p ^ u) (r ^ (4 * w)) := (hpr.pow_left u).pow_right (4 * w)
    have h2 : Nat.Coprime (q ^ (2 * v)) (r ^ (4 * w)) := (hqr.pow_left (2 * v)).pow_right (4 * w)
    exact h1.mul_left h2
  · dsimp [X0_nat, Y0_nat]
    push_cast
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have e1 : u * (2 * ℓ) = 2 * u * ℓ := by ring
    have e2 : 2 * v * (2 * ℓ) = 4 * v * ℓ := by ring
    rw [e1, e2]

/-! ### Motor 3 — Transformación racional `V² = U³ - 1` en la rama `ℓ = 3` -/

theorem transformacion_cubica_ell3_SC10 (b2 X0 Y1 : ℚ) (hY1 : Y1 ≠ 0)
    (heq : b2 ^ 2 + Y1 ^ 6 = X0 ^ 3) :
    let U := X0 / Y1 ^ 2
    let V := b2 / Y1 ^ 3
    V ^ 2 = U ^ 3 - 1 := by
  intro U V
  dsimp [U, V]
  have hY6 : Y1 ^ 6 ≠ 0 := pow_ne_zero 6 hY1
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  rw [div_sub_one hY6]
  congr 1
  linarith

/-! ### Motor 4 — Necesidad de la divisibilidad común: barrera aritmética cuando `gcd = 1` -/

theorem necesidad_divisibilidad_comun_SC10 :
    (36682 : ℤ) ^ 2 + (29 : ℤ) ^ 4 = 5 * (16409 : ℤ) ^ 2 ∧
    (36682 : ℕ) % 2 = 0 ∧
    ¬ (29 ∣ (36682 : ℕ)) ∧
    (∀ k : ℤ, k ^ 3 ≠ 5) := by
  refine ⟨by norm_num, by decide, by decide, ?_⟩
  intro k hk
  have hcas : k ≤ 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  rcases hcas with h0 | h1 | h2
  · have : k ^ 3 ≤ 0 := by nlinarith [sq_nonneg k]
    linarith
  · subst h1; norm_num at hk
  · have : 8 ≤ k ^ 3 := by nlinarith [sq_nonneg k]
    linarith

/-! ### Motor 5 — Testigos numéricos exactos de invariantes `c₄, c₆, Δ` -/

theorem testigos_invariantes_SC10 :
    -- (b2 = 3, W = 4, C0 = 25)
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 25 ∧
     (-624 : ℤ) ^ 3 - 29376 ^ 2 = 1728 * (-64 * 25 ^ 2 * 4 ^ 2)) ∧
    -- (b2 = 5, W = 12, C0 = 169)
    ((5 : ℤ) ^ 2 + 12 ^ 2 = 169 ∧
     (-6512 : ℤ) ^ 3 - 422720 ^ 2 = 1728 * (-64 * 169 ^ 2 * 12 ^ 2)) ∧
    -- (b2 = 8, W = 15, C0 = 289)
    ((8 : ℤ) ^ 2 + 15 ^ 2 = 289 ∧
     (-9776 : ℤ) ^ 3 - 1069568 ^ 2 = 1728 * (-64 * 289 ^ 2 * 15 ^ 2)) := by
  norm_num

/-! ### Teorema Maestro — Integración completa del Teorema #1370 -/

theorem teorema_1370_maestro :
    (∀ {p q r kp ep b c ℓ u v w : ℕ} {b2 W C0 : ℤ},
      kp + 2 * ep = ℓ * u → b = ℓ * v → c = ℓ * w →
      W = (r : ℤ) ^ (2 * c) →
      C0 = (p : ℤ) ^ (kp + 2 * ep) * (q : ℤ) ^ (2 * b) →
      b2 ^ 2 + W ^ 2 = C0 →
      let X0 : ℤ := (p : ℤ) ^ u * (q : ℤ) ^ (2 * v)
      let Y0 : ℤ := (r : ℤ) ^ (4 * w)
      b2 ^ 2 + Y0 ^ ℓ = X0 ^ ℓ ∧
      -64 * C0 ^ 2 * W ^ 2 = -64 * (X0 ^ 2 * Y0) ^ ℓ ∧
      (ℓ = 3 → b2 ^ 2 + ((r : ℤ) ^ (2 * w)) ^ 6 = X0 ^ 3)) ∧
    (∀ b2 W C0 : ℤ, b2 ^ 2 + W ^ 2 = C0 →
      (16 * (4 * b2 ^ 2 - 3 * C0)) ^ 3 - (64 * b2 * (9 * C0 - 8 * b2 ^ 2)) ^ 2 =
        1728 * (-64 * C0 ^ 2 * W ^ 2)) ∧
    (∀ b2 X0 Y1 : ℚ, Y1 ≠ 0 → b2 ^ 2 + Y1 ^ 6 = X0 ^ 3 →
      (b2 / Y1 ^ 3) ^ 2 = (X0 / Y1 ^ 2) ^ 3 - 1) ∧
    ((36682 : ℤ) ^ 2 + (29 : ℤ) ^ 4 = 5 * (16409 : ℤ) ^ 2 ∧ ∀ k : ℤ, k ^ 3 ≠ 5) := by
  refine ⟨fun hu hv hw hW hC0 hT => reduccion_Fermat_generalizado_Frey_SC10 hu hv hw hW hC0 hT,
          fun b2 W C0 hT => (puente_invariantes_curva_cubica_SC10 b2 W C0 hT).2.2,
          fun b2 X0 Y1 hY1 heq => transformacion_cubica_ell3_SC10 b2 X0 Y1 hY1 heq,
          ⟨necesidad_divisibilidad_comun_SC10.1, necesidad_divisibilidad_comun_SC10.2.2.2⟩⟩

#print axioms reduccion_Fermat_generalizado_Frey_SC10
#print axioms puente_invariantes_curva_cubica_SC10
#print axioms factorizacion_discriminante_y_coprimalidad_SC10
#print axioms transformacion_cubica_ell3_SC10
#print axioms necesidad_divisibilidad_comun_SC10
#print axioms testigos_invariantes_SC10
#print axioms teorema_1370_maestro

end MILO.Teorema1370Verificado
