import Mathlib

def wishpool_target_prop : Prop :=
  let Phase := Fin 4 → ℝ
  let potential (k a b c : ℝ) : Polynomial ℝ :=
    Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
      (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)

  let separationRemainder (R : Polynomial ℝ) (u v : ℝ) : Polynomial ℝ :=
    R.modByMonic (Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v)

  let hamiltonian (R : Polynomial ℝ) (z : Phase) : ℝ :=
    -z 2 * z 3 - z 0 * (z 3)^2 / 2 -
      (separationRemainder R (z 0) (z 1)).coeff 1 / 2

  let firstIntegral (R : Polynomial ℝ) (z : Phase) : ℝ :=
    ((z 2)^2 + 2 * z 0 * z 2 * z 3 + ((z 0)^2 - z 1) * (z 3)^2 -
      (separationRemainder R (z 0) (z 1)).coeff 0) / 2

  let coordinateDerivative (f : Phase → ℝ) (i : Fin 4) (z : Phase) : ℝ :=
    deriv (fun t : ℝ => f (fun j => z j + (if j = i then t else 0))) 0

  let rankZeroOnFiber (R : Polynomial ℝ) (z : Phase) : Prop :=
    hamiltonian R z = 0 ∧ firstIntegral R z = 0 ∧
      ∀ i : Fin 4, coordinateDerivative (hamiltonian R) i z = 0 ∧
        coordinateDerivative (firstIntegral R) i z = 0

  let doubleRootPoint (a b : ℝ) : Phase := ![a + b, a * b, 0, 0]

  let symplecticForm (z w : Phase) : ℝ :=
    z 0 * w 2 + z 1 * w 3 - z 2 * w 0 - z 3 * w 1

  let quadraticPart (f : Phase → ℝ) (z w : Phase) : ℝ :=
    (Finset.sum (Finset.univ : Finset (Fin 4)) (fun i =>
      Finset.sum (Finset.univ : Finset (Fin 4)) (fun j =>
        coordinateDerivative (coordinateDerivative f i) j z * w i * w j))) / 2

  let modeEnergy (sign q p : ℝ) : ℝ :=
    (p^2 - sign * q^2) / 2

  let hasWilliamsonForm (R : Polynomial ℝ) (z : Phase) (signA signB : ℝ) : Prop :=
    ∃ (linearChange : Phase ≃ₗ[ℝ] Phase) (hA hB fA fB : ℝ),
      (∀ x y, symplecticForm (linearChange x) (linearChange y) = symplecticForm x y) ∧
      hA * fB - hB * fA ≠ 0 ∧
      ∀ w : Phase,
        let energyA := modeEnergy signA (w 0) (w 2)
        let energyB := modeEnergy signB (w 1) (w 3)
        quadraticPart (hamiltonian R) z (linearChange w) = hA * energyA + hB * energyB ∧
        quadraticPart (firstIntegral R) z (linearChange w) = fA * energyA + fB * energyB

  let modeSign (r : ℝ) : ℝ := if 0 < r then 1 else -1
  ∀ k a b c : ℝ, k ≠ 0 → a < b → c ≠ a → c ≠ b →
    let R := potential k a b c
    (∀ z : Phase, rankZeroOnFiber R z ↔ z = doubleRootPoint a b) ∧
      hasWilliamsonForm R (doubleRootPoint a b)
        (modeSign (k * (a - c))) (modeSign (k * (b - c)))
