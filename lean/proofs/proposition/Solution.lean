import Target

private noncomputable def polyQ8D8C (u v : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v

private def remA8D8C (k a b c u v : ℝ) : ℝ :=
  let du := u - (a + b)
  let dv := v - a * b
  k * (du ^ 2 * (u ^ 2 - v) - (c * du ^ 2 + 2 * du * dv) * u + (2 * c * du * dv + dv ^ 2))

private def remB8D8C (k a b c u v : ℝ) : ℝ :=
  let du := u - (a + b)
  let dv := v - a * b
  k * (-du ^ 2 * u * v + (c * du ^ 2 + 2 * du * dv) * v - c * dv ^ 2)

private def dAdu8D8C (k a b c u v : ℝ) : ℝ :=
  k * (-2 * a ^ 2 * b - a ^ 2 * c + 2 * a ^ 2 * u - 2 * a * b ^ 2 - 4 * a * b * c +
    8 * a * b * u + 4 * a * c * u - 6 * a * u ^ 2 + 4 * a * v - b ^ 2 * c + 2 * b ^ 2 * u +
    4 * b * c * u - 6 * b * u ^ 2 + 4 * b * v - 3 * c * u ^ 2 + 2 * c * v + 4 * u ^ 3 -
    6 * u * v)

private def dAdv8D8C (k a b c u v : ℝ) : ℝ :=
  k * (-a ^ 2 - 4 * a * b - 2 * a * c + 4 * a * u - b ^ 2 - 2 * b * c + 4 * b * u +
    2 * c * u - 3 * u ^ 2 + 2 * v)

private def dBdu8D8C (k a b c u v : ℝ) : ℝ :=
  k * (-a ^ 2 * v - 4 * a * b * v - 2 * a * c * v + 4 * a * u * v - b ^ 2 * v - 2 * b * c * v +
    4 * b * u * v + 2 * c * u * v - 3 * u ^ 2 * v + 2 * v ^ 2)

private def dBdv8D8C (k a b c u v : ℝ) : ℝ :=
  k * (2 * a ^ 2 * b + a ^ 2 * c - a ^ 2 * u + 2 * a * b ^ 2 + 4 * a * b * c - 4 * a * b * u -
    2 * a * c * u + 2 * a * u ^ 2 - 4 * a * v + b ^ 2 * c - b ^ 2 * u - 2 * b * c * u +
    2 * b * u ^ 2 - 4 * b * v + c * u ^ 2 - 2 * c * v - u ^ 3 + 4 * u * v)

private lemma deg_linear_lt_two (A B : ℝ) :
    (Polynomial.C A * Polynomial.X + Polynomial.C B).degree < (2 : WithBot ℕ) := by
  have h1 : (Polynomial.C A * Polynomial.X).degree ≤ (1 : WithBot ℕ) := by
    calc (Polynomial.C A * Polynomial.X).degree
        ≤ (Polynomial.C A).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (1 : WithBot ℕ) := by
          rw [Polynomial.degree_X (R := ℝ)]
          exact add_le_add (Polynomial.degree_C_le (a := A)) le_rfl
      _ = (1 : WithBot ℕ) := by decide
  have h2 : (Polynomial.C B).degree ≤ (1 : WithBot ℕ) :=
    le_trans Polynomial.degree_C_le (by decide)
  have h3 : (Polynomial.C A * Polynomial.X + Polynomial.C B).degree ≤ (1 : WithBot ℕ) :=
    le_trans (Polynomial.degree_add_le _ _) (max_le h1 h2)
  exact lt_of_le_of_lt h3 (by decide)

private lemma polyQ8D8C_monic (u v : ℝ) : (polyQ8D8C u v).Monic := by
  have h1 : (Polynomial.C (-u) * Polynomial.X + Polynomial.C v).degree <
      ((Polynomial.X ^ 2 : Polynomial ℝ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact deg_linear_lt_two (-u) v
  have heq : polyQ8D8C u v = Polynomial.X ^ 2 + (Polynomial.C (-u) * Polynomial.X + Polynomial.C v) := by
    unfold polyQ8D8C
    simp only [map_neg]
    ring
  rw [heq]
  exact (Polynomial.monic_X_pow 2).add_of_left h1

private lemma polyQ8D8C_degree (u v : ℝ) : (polyQ8D8C u v).degree = 2 := by
  have h1 : (Polynomial.C (-u) * Polynomial.X + Polynomial.C v).degree <
      ((Polynomial.X ^ 2 : Polynomial ℝ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact deg_linear_lt_two (-u) v
  have heq : polyQ8D8C u v = Polynomial.X ^ 2 + (Polynomial.C (-u) * Polynomial.X + Polynomial.C v) := by
    unfold polyQ8D8C
    simp only [map_neg]
    ring
  rw [heq, Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]; rfl

private lemma linear_degree_lt_polyQ (A B u v : ℝ) :
    (Polynomial.C A * Polynomial.X + Polynomial.C B).degree < (polyQ8D8C u v).degree := by
  rw [polyQ8D8C_degree]
  exact deg_linear_lt_two A B

private lemma poly_decomp_8D8C (k a b c u v : ℝ) :
    Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
        (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c) =
      polyQ8D8C u v *
        (polyQ8D8C u v * (Polynomial.C k * (Polynomial.X - Polynomial.C (2 * a + 2 * b + c - 2 * u))) -
          (Polynomial.C (dAdv8D8C k a b c u v) * Polynomial.X + Polynomial.C (dBdv8D8C k a b c u v))) +
      (Polynomial.C (remA8D8C k a b c u v) * Polynomial.X + Polynomial.C (remB8D8C k a b c u v)) := by
  unfold polyQ8D8C dAdv8D8C dBdv8D8C remA8D8C remB8D8C
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

private lemma modByMonic_8D8C (k a b c u v : ℝ) :
    (Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
        (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)).modByMonic
        (polyQ8D8C u v) =
      Polynomial.C (remA8D8C k a b c u v) * Polynomial.X + Polynomial.C (remB8D8C k a b c u v) := by
  rw [poly_decomp_8D8C k a b c u v, Polynomial.add_modByMonic]
  have hQ := polyQ8D8C_monic u v
  have hzero : (polyQ8D8C u v *
      (polyQ8D8C u v * (Polynomial.C k * (Polynomial.X - Polynomial.C (2 * a + 2 * b + c - 2 * u))) -
        (Polynomial.C (dAdv8D8C k a b c u v) * Polynomial.X + Polynomial.C (dBdv8D8C k a b c u v)))) %ₘ
      polyQ8D8C u v = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr ⟨_, rfl⟩
  rw [hzero, zero_add]
  exact (Polynomial.modByMonic_eq_self_iff hQ).mpr (linear_degree_lt_polyQ _ _ u v)

private lemma coeff1_mod_8D8C (k a b c u v : ℝ) :
    ((Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
        (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)).modByMonic
        (Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v)).coeff 1 =
      remA8D8C k a b c u v := by
  change ((Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
      (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)).modByMonic
      (polyQ8D8C u v)).coeff 1 = _
  rw [modByMonic_8D8C]
  simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma coeff0_mod_8D8C (k a b c u v : ℝ) :
    ((Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
        (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)).modByMonic
        (Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v)).coeff 0 =
      remB8D8C k a b c u v := by
  change ((Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
      (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)).modByMonic
      (polyQ8D8C u v)).coeff 0 = _
  rw [modByMonic_8D8C]
  simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]

private lemma deriv_poly4_at_zero (a0 a1 a2 a3 a4 : ℝ) :
    deriv (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) 0 = a1 := by
  have hid := hasDerivAt_id (0 : ℝ)
  have h := ((((hasDerivAt_const (0 : ℝ) a0).add ((hasDerivAt_const (0 : ℝ) a1).mul hid)).add
    ((hasDerivAt_const (0 : ℝ) a2).mul (hid.pow 2))).add
    ((hasDerivAt_const (0 : ℝ) a3).mul (hid.pow 3))).add
    ((hasDerivAt_const (0 : ℝ) a4).mul (hid.pow 4))
  have h' : HasDerivAt (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4) _ 0 := h
  rw [h'.deriv]
  simp only [id_eq]
  ring

private noncomputable def H8D8C (k a b c : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  -z 2 * z 3 - z 0 * (z 3) ^ 2 / 2 - remA8D8C k a b c (z 0) (z 1) / 2

private noncomputable def F8D8C (k a b c : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  ((z 2) ^ 2 + 2 * z 0 * z 2 * z 3 + ((z 0) ^ 2 - z 1) * (z 3) ^ 2 -
    remB8D8C k a b c (z 0) (z 1)) / 2

private noncomputable def dH8D8C (k a b c : ℝ) (i : Fin 4) (z : Fin 4 → ℝ) : ℝ :=
  match i with
  | 0 => -(z 3) ^ 2 / 2 - dAdu8D8C k a b c (z 0) (z 1) / 2
  | 1 => -dAdv8D8C k a b c (z 0) (z 1) / 2
  | 2 => -z 3
  | 3 => -z 2 - z 0 * z 3

private noncomputable def dF8D8C (k a b c : ℝ) (i : Fin 4) (z : Fin 4 → ℝ) : ℝ :=
  match i with
  | 0 => z 2 * z 3 + z 0 * (z 3) ^ 2 - dBdu8D8C k a b c (z 0) (z 1) / 2
  | 1 => -(z 3) ^ 2 / 2 - dBdv8D8C k a b c (z 0) (z 1) / 2
  | 2 => z 2 + z 0 * z 3
  | 3 => z 0 * z 2 + ((z 0) ^ 2 - z 1) * z 3

private lemma coordDeriv_H8D8C (k a b c : ℝ) (i : Fin 4) (z : Fin 4 → ℝ) :
    deriv (fun t : ℝ => H8D8C k a b c (fun j => z j + (if j = i then t else 0))) 0 =
      dH8D8C k a b c i z := by
  fin_cases i
  · have h : (fun t : ℝ => H8D8C k a b c (fun j => z j + (if j = ⟨0, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          H8D8C k a b c z +
          dH8D8C k a b c 0 z * t +
          (-k * (a ^ 2 + 4 * a * b + 2 * a * c - 6 * a * z 0 + b ^ 2 + 2 * b * c -
            6 * b * z 0 - 3 * c * z 0 + 6 * (z 0) ^ 2 - 3 * z 1) / 2) * t ^ 2 +
          (-k * (-2 * a - 2 * b - c + 4 * z 0) / 2) * t ^ 3 +
          (-k / 2) * t ^ 4) := by
      funext t
      simp only [H8D8C, dH8D8C, remA8D8C, dAdu8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)
  · have h : (fun t : ℝ => H8D8C k a b c (fun j => z j + (if j = ⟨1, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          H8D8C k a b c z +
          dH8D8C k a b c 1 z * t +
          (-k / 2) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
      funext t
      simp only [H8D8C, dH8D8C, remA8D8C, dAdv8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)
  · have h : (fun t : ℝ => H8D8C k a b c (fun j => z j + (if j = ⟨2, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          H8D8C k a b c z +
          dH8D8C k a b c 2 z * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
      funext t
      simp only [H8D8C, dH8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)
  · have h : (fun t : ℝ => H8D8C k a b c (fun j => z j + (if j = ⟨3, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          H8D8C k a b c z +
          dH8D8C k a b c 3 z * t + (-z 0 / 2) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
      funext t
      simp only [H8D8C, dH8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)

private lemma coordDeriv_F8D8C (k a b c : ℝ) (i : Fin 4) (z : Fin 4 → ℝ) :
    deriv (fun t : ℝ => F8D8C k a b c (fun j => z j + (if j = i then t else 0))) 0 =
      dF8D8C k a b c i z := by
  fin_cases i
  · have h : (fun t : ℝ => F8D8C k a b c (fun j => z j + (if j = ⟨0, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          F8D8C k a b c z +
          dF8D8C k a b c 0 z * t +
          ((z 3) ^ 2 / 2 - k * (2 * a + 2 * b + c - 3 * z 0) * z 1 / 2) * t ^ 2 +
          (k * z 1 / 2) * t ^ 3 + 0 * t ^ 4) := by
      funext t
      simp only [F8D8C, dF8D8C, remB8D8C, dBdu8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)
  · have h : (fun t : ℝ => F8D8C k a b c (fun j => z j + (if j = ⟨1, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          F8D8C k a b c z +
          dF8D8C k a b c 1 z * t +
          (-k * (-2 * a - 2 * b - c + 2 * z 0) / 2) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
      funext t
      simp only [F8D8C, dF8D8C, remB8D8C, dBdv8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)
  · have h : (fun t : ℝ => F8D8C k a b c (fun j => z j + (if j = ⟨2, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          F8D8C k a b c z +
          dF8D8C k a b c 2 z * t + (1 / 2 : ℝ) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
      funext t
      simp only [F8D8C, dF8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)
  · have h : (fun t : ℝ => F8D8C k a b c (fun j => z j + (if j = ⟨3, by decide⟩ then t else 0))) =
        (fun t : ℝ =>
          F8D8C k a b c z +
          dF8D8C k a b c 3 z * t + (((z 0) ^ 2 - z 1) / 2) * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4) := by
      funext t
      simp only [F8D8C, dF8D8C]
      norm_num
      ring
    exact (congrArg (fun f => deriv f 0) h).trans (deriv_poly4_at_zero _ _ _ _ _)

private lemma unique_rankZero_8D8C (k a b c : ℝ) (hk : k ≠ 0) (hab : a < b)
    (hca : c ≠ a) (hcb : c ≠ b) (z : Fin 4 → ℝ)
    (hH : H8D8C k a b c z = 0) (hF : F8D8C k a b c z = 0)
    (hd : ∀ i : Fin 4, dH8D8C k a b c i z = 0 ∧ dF8D8C k a b c i z = 0) :
    z = ![a + b, a * b, 0, 0] := by
  have hz3 : z 3 = 0 := by
    have h2 := (hd 2).1
    simp only [dH8D8C] at h2
    linarith
  have hz2 : z 2 = 0 := by
    have h2 := (hd 2).2
    simp only [dF8D8C, hz3] at h2
    linarith
  have hA0 : remA8D8C k a b c (z 0) (z 1) = 0 := by
    simp only [H8D8C, hz2, hz3] at hH
    linarith
  have hB0 : remB8D8C k a b c (z 0) (z 1) = 0 := by
    simp only [F8D8C, hz2, hz3] at hF
    linarith
  have hdAdv0 : dAdv8D8C k a b c (z 0) (z 1) = 0 := by
    have h1 := (hd 1).1
    simp only [dH8D8C] at h1
    linarith
  have hdBdv0 : dBdv8D8C k a b c (z 0) (z 1) = 0 := by
    have h1 := (hd 1).2
    simp only [dF8D8C, hz3] at h1
    linarith
  set u := z 0
  set v := z 1
  set d := 2 * a + 2 * b + c - 2 * u
  have hdecomp := poly_decomp_8D8C k a b c u v
  rw [hA0, hB0, hdAdv0, hdBdv0] at hdecomp
  simp only [map_zero, zero_mul, add_zero, sub_zero] at hdecomp
  have hCk : (Polynomial.C k : Polynomial ℝ) ≠ 0 := Polynomial.C_ne_zero.mpr hk
  have hfac : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) ^ 2 *
      (Polynomial.X - Polynomial.C c) = (polyQ8D8C u v) ^ 2 * (Polynomial.X - Polynomial.C d) := by
    apply mul_left_cancel₀ hCk
    have h1 : Polynomial.C k *
        (((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) ^ 2 *
          (Polynomial.X - Polynomial.C c)) =
        Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
          (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c) := by ring
    rw [h1, hdecomp]
    ring
  have hXc : (Polynomial.X - Polynomial.C c : Polynomial ℝ) ≠ 0 :=
    (Polynomial.monic_X_sub_C c).ne_zero
  have hQc : (polyQ8D8C u v).eval c ≠ 0 := by
    intro hroot
    have hdvd1 : (Polynomial.X - Polynomial.C c) ∣ polyQ8D8C u v :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hdvd1 with ⟨q1, hq1⟩
    have hfac2 : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) ^ 2 *
        (Polynomial.X - Polynomial.C c) =
        ((Polynomial.X - Polynomial.C c) * q1 ^ 2 * (Polynomial.X - Polynomial.C d)) *
          (Polynomial.X - Polynomial.C c) := by
      rw [hfac, hq1]; ring
    have hfac3 := mul_right_cancel₀ hXc hfac2
    have hev := congrArg (Polynomial.eval c) hfac3
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hev
    have hne : ((c - a) * (c - b)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hcb))
    exact hne hev
  have hdc : d = c := by
    have hev := congrArg (Polynomial.eval c) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero] at hev
    have hcd : c - d = 0 := by
      rcases mul_eq_zero.mp hev.symm with hq0 | hcd0
      · exfalso; exact hQc (eq_zero_of_pow_eq_zero hq0)
      · exact hcd0
    linarith
  rw [hdc] at hfac
  have hsq : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) ^ 2 =
      (polyQ8D8C u v) ^ 2 := mul_right_cancel₀ hXc hfac
  have hQeq : polyQ8D8C u v = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq.symm with hpos | hneg
    · exact hpos
    · exfalso
      have hc2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hneg
      have hL : (polyQ8D8C u v).coeff 2 = 1 := by
        unfold polyQ8D8C
        simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      have hR : (-((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))).coeff 2 = -1 := by
        have hrew : -((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) =
            -(Polynomial.X ^ 2) + Polynomial.C (a + b) * Polynomial.X - Polynomial.C (a * b) := by
          simp only [map_add, map_mul]; ring
        rw [hrew]
        simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
          Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      rw [hL, hR] at hc2
      linarith
  have hu : u = a + b := by
    have hc1 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hQeq
    have hL : (polyQ8D8C u v).coeff 1 = -u := by
      unfold polyQ8D8C
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    have hR : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).coeff 1 = -(a + b) := by
      have hrew : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
          Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
        simp only [map_add, map_mul]; ring
      rw [hrew]
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hL, hR] at hc1
    linarith
  have hv : v = a * b := by
    have hc0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hQeq
    have hL : (polyQ8D8C u v).coeff 0 = v := by
      unfold polyQ8D8C
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    have hR : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).coeff 0 = a * b := by
      have hrew : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
          Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
        simp only [map_add, map_mul]; ring
      rw [hrew]
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hL, hR] at hc0
    exact hc0
  ext i
  fin_cases i
  · exact hu
  · exact hv
  · exact hz2
  · exact hz3

private lemma hessH_at_eq (k a b c : ℝ) (i j : Fin 4) :
    deriv (fun t : ℝ => dH8D8C k a b c i (fun l => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) l +
      (if l = j then t else 0))) 0 =
    match i, j with
    | 0, 0 => -k * (a ^ 2 + a * b - a * c + b ^ 2 - b * c)
    | 0, 1 => k * (a + b - c)
    | 1, 0 => k * (a + b - c)
    | 1, 1 => -k
    | 2, 3 => -1
    | 3, 2 => -1
    | 3, 3 => -(a + b)
    | _, _ => 0 := by
  fin_cases i <;> fin_cases j
  · refine (congrArg (fun f => deriv f 0) ?_).trans
      (deriv_poly4_at_zero 0 (-k * (a ^ 2 + a * b - a * c + b ^ 2 - b * c))
        (-k * (6 * a + 6 * b - 3 * c) / 2) (-2 * k) 0)
    funext t; simp [dH8D8C, dAdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans
      (deriv_poly4_at_zero 0 (k * (a + b - c)) 0 0 0)
    funext t; simp [dH8D8C, dAdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C, dAdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 (-1 / 2) 0 0)
    funext t; simp [dH8D8C, dAdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans
      (deriv_poly4_at_zero 0 (k * (a + b - c)) (3 * k / 2) 0 0)
    funext t; simp [dH8D8C, dAdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 (-k) 0 0 0)
    funext t; simp [dH8D8C, dAdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C, dAdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C, dAdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 (-1) 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 (-1) 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 (-(a + b)) 0 0 0)
    funext t; simp [dH8D8C]; try ring; try (right; trivial)

private lemma hessH_at_eq_clean (k a b c : ℝ) (w : Fin 4 → ℝ) :
    (Finset.sum (Finset.univ : Finset (Fin 4)) (fun i =>
      Finset.sum (Finset.univ : Finset (Fin 4)) (fun j =>
        deriv (fun t : ℝ => dH8D8C k a b c i (fun l => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) l +
          (if l = j then t else 0))) 0 * w i * w j))) / 2 =
      -w 2 * w 3 - (a + b) * (w 3) ^ 2 / 2 -
        k * ((a ^ 2 + a * b - a * c + b ^ 2 - b * c) * (w 0) ^ 2 -
          2 * (a + b - c) * w 0 * w 1 + (w 1) ^ 2) / 2 := by
  have hdd (i j : Fin 4) := hessH_at_eq k a b c i j
  simp only [Fin.sum_univ_four, hdd]
  ring

private lemma hessF_at_eq (k a b c : ℝ) (i j : Fin 4) :
    deriv (fun t : ℝ => dF8D8C k a b c i (fun l => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) l +
      (if l = j then t else 0))) 0 =
    match i, j with
    | 0, 0 => k * a * b * (a + b - c)
    | 0, 1 => -k * a * b
    | 1, 0 => -k * a * b
    | 1, 1 => k * c
    | 2, 2 => 1
    | 2, 3 => a + b
    | 3, 2 => a + b
    | 3, 3 => (a + b) ^ 2 - a * b
    | _, _ => 0 := by
  fin_cases i <;> fin_cases j
  · refine (congrArg (fun f => deriv f 0) ?_).trans
      (deriv_poly4_at_zero 0 (k * a * b * (a + b - c)) (3 * k * a * b / 2) 0 0)
    funext t; simp [dF8D8C, dBdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans
      (deriv_poly4_at_zero 0 (-k * a * b) (-k) 0 0)
    funext t; simp [dF8D8C, dBdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dF8D8C, dBdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 (a + b) 0 0)
    funext t; simp [dF8D8C, dBdu8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans
      (deriv_poly4_at_zero 0 (-k * a * b) (k * (a + b - c) / 2) (k / 2) 0)
    funext t; simp [dF8D8C, dBdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 (k * c) 0 0 0)
    funext t; simp [dF8D8C, dBdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dF8D8C, dBdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 (-1 / 2) 0 0)
    funext t; simp [dF8D8C, dBdv8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 1 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 (a + b) 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 0 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans (deriv_poly4_at_zero 0 (a + b) 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)
  · refine (congrArg (fun f => deriv f 0) ?_).trans
      (deriv_poly4_at_zero 0 ((a + b) ^ 2 - a * b) 0 0 0)
    funext t; simp [dF8D8C]; try ring; try (right; trivial)

private lemma hessF_at_eq_clean (k a b c : ℝ) (w : Fin 4 → ℝ) :
    (Finset.sum (Finset.univ : Finset (Fin 4)) (fun i =>
      Finset.sum (Finset.univ : Finset (Fin 4)) (fun j =>
        deriv (fun t : ℝ => dF8D8C k a b c i (fun l => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) l +
          (if l = j then t else 0))) 0 * w i * w j))) / 2 =
      ((w 2) ^ 2 + 2 * (a + b) * w 2 * w 3 + ((a + b) ^ 2 - a * b) * (w 3) ^ 2) / 2 +
        k * (a * b * (a + b - c) * (w 0) ^ 2 - 2 * a * b * w 0 * w 1 + c * (w 1) ^ 2) / 2 := by
  have hdd (i j : Fin 4) := hessF_at_eq k a b c i j
  simp only [Fin.sum_univ_four, hdd]
  ring

private lemma modeSign_mul_abs (r : ℝ) (hr : r ≠ 0) :
    (if 0 < r then (1 : ℝ) else -1) * |r| = r := by
  by_cases h : 0 < r
  · rw [if_pos h, one_mul, abs_of_pos h]
  · rw [if_neg h, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hr)]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  intro k a b c hk hab hca hcb
  dsimp only
  have hH_eq : ∀ z : Fin 4 → ℝ,
      (-z 2 * z 3 - z 0 * (z 3) ^ 2 / 2 -
        ((Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
          (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)).modByMonic
          (Polynomial.X ^ 2 - Polynomial.C (z 0) * Polynomial.X + Polynomial.C (z 1))).coeff 1 / 2) =
      H8D8C k a b c z := by
    intro z
    rw [coeff1_mod_8D8C]
    rfl
  have hF_eq : ∀ z : Fin 4 → ℝ,
      (((z 2) ^ 2 + 2 * z 0 * z 2 * z 3 + ((z 0) ^ 2 - z 1) * (z 3) ^ 2 -
        ((Polynomial.C k * (Polynomial.X - Polynomial.C a) ^ 2 *
          (Polynomial.X - Polynomial.C b) ^ 2 * (Polynomial.X - Polynomial.C c)).modByMonic
          (Polynomial.X ^ 2 - Polynomial.C (z 0) * Polynomial.X + Polynomial.C (z 1))).coeff 0) / 2) =
      F8D8C k a b c z := by
    intro z
    rw [coeff0_mod_8D8C]
    rfl
  constructor
  · intro z
    constructor
    · rintro ⟨hH, hF, hd⟩
      rw [hH_eq] at hH
      rw [hF_eq] at hF
      have hd' : ∀ i : Fin 4, dH8D8C k a b c i z = 0 ∧ dF8D8C k a b c i z = 0 := by
        intro i
        have ⟨hiH, hiF⟩ := hd i
        simp_rw [coeff1_mod_8D8C] at hiH
        simp_rw [coeff0_mod_8D8C] at hiF
        change deriv (fun t : ℝ => H8D8C k a b c (fun j => z j + (if j = i then t else 0))) 0 = 0 at hiH
        change deriv (fun t : ℝ => F8D8C k a b c (fun j => z j + (if j = i then t else 0))) 0 = 0 at hiF
        rw [coordDeriv_H8D8C] at hiH
        rw [coordDeriv_F8D8C] at hiF
        exact ⟨hiH, hiF⟩
      exact unique_rankZero_8D8C k a b c hk hab hca hcb z hH hF hd'
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hH_eq]
        simp only [H8D8C, remA8D8C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      · rw [hF_eq]
        simp only [F8D8C, remB8D8C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      · intro i
        simp_rw [coeff1_mod_8D8C, coeff0_mod_8D8C]
        change deriv (fun t : ℝ => H8D8C k a b c (fun j => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) j + (if j = i then t else 0))) 0 = 0 ∧ deriv (fun t : ℝ => F8D8C k a b c (fun j => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) j + (if j = i then t else 0))) 0 = 0
        rw [coordDeriv_H8D8C, coordDeriv_F8D8C]
        fin_cases i <;>
        · simp only [dH8D8C, dF8D8C, dAdu8D8C, dAdv8D8C, dBdu8D8C, dBdv8D8C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          constructor <;> ring
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have hka : k * (a - c) ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr (Ne.symm hca))
    have hkb : k * (b - c) ≠ 0 := mul_ne_zero hk (sub_ne_zero.mpr (Ne.symm hcb))
    set αA : ℝ := |k * (a - c)| * (b - a) ^ 2
    set αB : ℝ := |k * (b - c)| * (b - a) ^ 2
    have hαA_pos : 0 < αA := mul_pos (abs_pos.mpr hka) (sq_pos_of_ne_zero hba)
    have hαB_pos : 0 < αB := mul_pos (abs_pos.mpr hkb) (sq_pos_of_ne_zero hba)
    set rA : ℝ := Real.sqrt (Real.sqrt αA)
    set rB : ℝ := Real.sqrt (Real.sqrt αB)
    have hrA_pos : 0 < rA := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hαA_pos)
    have hrB_pos : 0 < rB := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hαB_pos)
    have hrA_ne : rA ≠ 0 := ne_of_gt hrA_pos
    have hrB_ne : rB ≠ 0 := ne_of_gt hrB_pos
    have hrA4 : rA ^ 4 = αA := by
      have h1 : rA ^ 2 = Real.sqrt αA := Real.sq_sqrt (Real.sqrt_nonneg αA)
      calc rA ^ 4 = (rA ^ 2) ^ 2 := by ring
        _ = (Real.sqrt αA) ^ 2 := by rw [h1]
        _ = αA := Real.sq_sqrt (le_of_lt hαA_pos)
    have hrB4 : rB ^ 4 = αB := by
      have h1 : rB ^ 2 = Real.sqrt αB := Real.sq_sqrt (Real.sqrt_nonneg αB)
      calc rB ^ 4 = (rB ^ 2) ^ 2 := by ring
        _ = (Real.sqrt αB) ^ 2 := by rw [h1]
        _ = αB := Real.sq_sqrt (le_of_lt hαB_pos)
    let linearChange : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun w =>
          ![w 0 / rA + w 1 / rB,
            b * (w 0 / rA) + a * (w 1 / rB),
            (b * (rB * w 3) - a * (rA * w 2)) / (b - a),
            (rA * w 2 - rB * w 3) / (b - a)]
        invFun := fun z =>
          ![rA * (a * z 0 - z 1) / (a - b),
            rB * (b * z 0 - z 1) / (b - a),
            (z 2 + b * z 3) / rA,
            (z 2 + a * z 3) / rB]
        map_add' := by
          intro x y
          ext i
          fin_cases i <;> simp <;> ring
        map_smul' := by
          intro s x
          ext i
          fin_cases i <;> simp <;> ring
        left_inv := by
          intro w
          ext i
          have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (ne_of_lt hab)
          fin_cases i <;> simp <;> (field_simp [hrA_ne, hrB_ne, hba, hab_ne]; ring)
        right_inv := by
          intro z
          ext i
          have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (ne_of_lt hab)
          fin_cases i <;> simp <;> (field_simp [hrA_ne, hrB_ne, hba, hab_ne]; ring) }
    refine ⟨linearChange, -(rA ^ 2) / (b - a), rB ^ 2 / (b - a),
      b * rA ^ 2 / (b - a), -(a * rB ^ 2) / (b - a), ?_, ?_, ?_⟩
    · intro x y
      simp only [linearChange, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hrA_ne, hrB_ne, hba]
      ring
    · have hdet : -(rA ^ 2) / (b - a) * (-(a * rB ^ 2) / (b - a)) -
          rB ^ 2 / (b - a) * (b * rA ^ 2 / (b - a)) = -(rA ^ 2 * rB ^ 2) / (b - a) := by
        field_simp [hba]; ring
      rw [hdet]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hrA_ne) (pow_ne_zero 2 hrB_ne))) hba
    · intro w
      have hsA : (if 0 < k * (a - c) then (1 : ℝ) else -1) * rA ^ 4 = k * (a - c) * (b - a) ^ 2 := by
        rw [hrA4]
        calc (if 0 < k * (a - c) then (1 : ℝ) else -1) * (|k * (a - c)| * (b - a) ^ 2)
            = ((if 0 < k * (a - c) then (1 : ℝ) else -1) * |k * (a - c)|) * (b - a) ^ 2 := by ring
          _ = k * (a - c) * (b - a) ^ 2 := by rw [modeSign_mul_abs _ hka]
      have hsB : (if 0 < k * (b - c) then (1 : ℝ) else -1) * rB ^ 4 = k * (b - c) * (b - a) ^ 2 := by
        rw [hrB4]
        calc (if 0 < k * (b - c) then (1 : ℝ) else -1) * (|k * (b - c)| * (b - a) ^ 2)
            = ((if 0 < k * (b - c) then (1 : ℝ) else -1) * |k * (b - c)|) * (b - a) ^ 2 := by ring
          _ = k * (b - c) * (b - a) ^ 2 := by rw [modeSign_mul_abs _ hkb]
      constructor
      · simp_rw [coeff1_mod_8D8C]
        have hcdH : ∀ (i : Fin 4) (z0 z1 z2 z3 : ℝ), deriv (fun t : ℝ => -(z2 + if (2 : Fin 4) = i then t else 0) * (z3 + if (3 : Fin 4) = i then t else 0) - (z0 + if (0 : Fin 4) = i then t else 0) * (z3 + if (3 : Fin 4) = i then t else 0) ^ 2 / 2 - remA8D8C k a b c (z0 + if (0 : Fin 4) = i then t else 0) (z1 + if (1 : Fin 4) = i then t else 0) / 2) 0 = dH8D8C k a b c i ![z0, z1, z2, z3] := fun i z0 z1 z2 z3 => coordDeriv_H8D8C k a b c i ![z0, z1, z2, z3]
        simp_rw [hcdH]
        have hvec : ∀ (j : Fin 4) (t : ℝ), ![((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 0 + if (0 : Fin 4) = j then t else 0), ((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 1 + if (1 : Fin 4) = j then t else 0), ((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 2 + if (2 : Fin 4) = j then t else 0), ((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 3 + if (3 : Fin 4) = j then t else 0)] = (fun l => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) l + if l = j then t else 0) := by intro j t; ext l; fin_cases l <;> rfl
        simp_rw [hvec]
        rw [hessH_at_eq_clean]
        simp only [linearChange, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : (if 0 < k * (a - c) then (1 : ℝ) else -1) =
            k * (a - c) * (b - a) ^ 2 / rA ^ 4 := by
          rw [eq_div_iff (pow_ne_zero 4 hrA_ne)]; exact hsA
        have h2 : (if 0 < k * (b - c) then (1 : ℝ) else -1) =
            k * (b - c) * (b - a) ^ 2 / rB ^ 4 := by
          rw [eq_div_iff (pow_ne_zero 4 hrB_ne)]; exact hsB
        rw [h1, h2]
        field_simp [hrA_ne, hrB_ne, hba]
        ring
      · simp_rw [coeff0_mod_8D8C]
        have hcdF : ∀ (i : Fin 4) (z0 z1 z2 z3 : ℝ), deriv (fun t : ℝ => ((z2 + if (2 : Fin 4) = i then t else 0) ^ 2 + 2 * (z0 + if (0 : Fin 4) = i then t else 0) * (z2 + if (2 : Fin 4) = i then t else 0) * (z3 + if (3 : Fin 4) = i then t else 0) + ((z0 + if (0 : Fin 4) = i then t else 0) ^ 2 - (z1 + if (1 : Fin 4) = i then t else 0)) * (z3 + if (3 : Fin 4) = i then t else 0) ^ 2 - remB8D8C k a b c (z0 + if (0 : Fin 4) = i then t else 0) (z1 + if (1 : Fin 4) = i then t else 0)) / 2) 0 = dF8D8C k a b c i ![z0, z1, z2, z3] := fun i z0 z1 z2 z3 => coordDeriv_F8D8C k a b c i ![z0, z1, z2, z3]
        simp_rw [hcdF]
        have hvec : ∀ (j : Fin 4) (t : ℝ), ![((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 0 + if (0 : Fin 4) = j then t else 0), ((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 1 + if (1 : Fin 4) = j then t else 0), ((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 2 + if (2 : Fin 4) = j then t else 0), ((![a + b, a * b, 0, 0] : Fin 4 → ℝ) 3 + if (3 : Fin 4) = j then t else 0)] = (fun l => (![a + b, a * b, 0, 0] : Fin 4 → ℝ) l + if l = j then t else 0) := by intro j t; ext l; fin_cases l <;> rfl
        simp_rw [hvec]
        rw [hessF_at_eq_clean]
        simp only [linearChange, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h1 : (if 0 < k * (a - c) then (1 : ℝ) else -1) =
            k * (a - c) * (b - a) ^ 2 / rA ^ 4 := by
          rw [eq_div_iff (pow_ne_zero 4 hrA_ne)]; exact hsA
        have h2 : (if 0 < k * (b - c) then (1 : ℝ) else -1) =
            k * (b - c) * (b - a) ^ 2 / rB ^ 4 := by
          rw [eq_div_iff (pow_ne_zero 4 hrB_ne)]; exact hsB
        rw [h1, h2]
        field_simp [hrA_ne, hrB_ne, hba]
        ring
