import RBoundAndMihlin.FamilyAlgebraAndHulls
import RBoundAndMihlin.SharpHaarVariation

/-!
# Averaged dyadic martingale differences on the circle

The dyadic martingale transforms on `2^K` points, averaged over translations of the dyadic
filtration, are Fourier multipliers.  Letting `K → ∞` gives the symbols `ψ(2^{-i} k)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The values of the Haar function on a block of length `L`. -/
def haarSign (L v : ℕ) : ℂ := if v < L / 2 then 1 else -1

/-- The Haar projection of a sequence at the scale `L`. -/
noncomputable def haarDiff (L : ℕ) (F : ℕ → X) (n : ℕ) : X :=
  haarSign L (n % L) • ((L : ℂ)⁻¹ • ∑ v ∈ Finset.range L, haarSign L v • F (L * (n / L) + v))

/-- The average over the block of length `L` which contains `n`. -/
noncomputable def blockAverage (L : ℕ) (F : ℕ → X) (n : ℕ) : X :=
  (L : ℂ)⁻¹ • ∑ v ∈ Finset.range L, F (L * (n / L) + v)

/-- The Haar projections are the differences of consecutive conditional expectations. -/
theorem haarDiff_eq_sub {H : ℕ} (hH : 0 < H) (F : ℕ → X) (n : ℕ) :
    haarDiff (2 * H) F n = blockAverage H F n - blockAverage (2 * H) F n := by
  set a := n / (2 * H) with ha
  set u := n % (2 * H) with hu
  have hn : 2 * H * a + u = n := Nat.div_add_mod n (2 * H)
  have hu' : u < 2 * H := Nat.mod_lt _ (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * H * a := ⟨_, rfl⟩
  rw [← hb] at hn
  set A := ∑ v ∈ Finset.range H, F (b + v) with hA
  set B := ∑ v ∈ Finset.range H, F (b + (H + v)) with hB
  have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have s1 : ∑ v ∈ Finset.range (2 * H), haarSign (2 * H) v • F (b + v) = A - B := by
    rw [two_mul, Finset.sum_range_add, sub_eq_add_neg, hA, hB, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_range] at hv
      rw [haarSign, ite_eq_left (by omega), one_smul]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [haarSign, ite_eq_right (by omega), neg_one_smul]
  have s2 : ∑ v ∈ Finset.range (2 * H), F (b + v) = A + B := by
    rw [two_mul, Finset.sum_range_add]
  have hhalf : ((2 * H : ℕ) : ℂ)⁻¹ = 2⁻¹ * (H : ℂ)⁻¹ := by push_cast; rw [mul_inv]
  rw [haarDiff, blockAverage, blockAverage, ← ha, ← hu, ← hb, s1, s2, hhalf]
  by_cases h : u < H
  · have hd : n / H = 2 * a := by
      rw [← hn, show b + u = u + H * (2 * a) by rw [hb]; ring, Nat.add_mul_div_left _ _ hH,
        Nat.div_eq_of_lt h, zero_add]
    rw [hd, haarSign, ite_eq_left (by omega), one_smul, show H * (2 * a) = b by rw [hb]; ring, ← hA]
    rw [mul_smul, mul_smul, smul_sub, smul_add, ← sub_eq_zero]
    module
  · have hd : n / H = 2 * a + 1 := by
      rw [← hn, show b + u = (u - H) + H * (2 * a + 1) by
        have h1 : H * (2 * a + 1) = b + H := by rw [hb]; ring
        omega, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt (by omega), zero_add]
    have hB' : ∑ v ∈ Finset.range H, F (H * (2 * a + 1) + v) = B := by
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1; rw [hb]; ring
    rw [hd, haarSign, ite_eq_right (by omega), neg_one_smul, hB']
    rw [mul_smul, mul_smul, smul_sub, smul_add, ← sub_eq_zero]
    module

/-- `B` is a constant in the randomised inequality for dyadic martingale differences:
`E ‖∑_{i<J} ε_i Δ_i F‖^p ≤ B^p E ‖F‖^p` for functions `F` on `2^K` equally likely points. It is at
most the unconditionality constant of martingale differences in `L^p(X)`. -/
def HaarBound (p : ℝ≥0∞) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (B : ℝ≥0∞) : Prop :=
  ∀ (K J : ℕ), J ≤ K → ∀ F : ℕ → X,
    ∑ n ∈ Finset.range (2 ^ K),
        randNorm p (fun i : Fin J => haarDiff (2 ^ (K - i)) F n) ^ p.toReal ≤
      B ^ p.toReal * ∑ n ∈ Finset.range (2 ^ K), ‖F n‖ₑ ^ p.toReal

variable {κ : Type*} [Fintype κ]

/-- A trigonometric polynomial with frequencies `ν` and coefficients `v`. -/
noncomputable def trig (ν : κ → ℤ) (v : κ → X) (x : UnitAddCircle) : X :=
  ∑ a, ph (ν a • x) • v a

@[fun_prop]
theorem continuous_trig (ν : κ → ℤ) (v : κ → X) : Continuous (trig ν v) := by
  unfold trig
  refine continuous_finsetSum _ fun a _ => ?_
  exact (continuous_ph.comp (continuous_zsmul (ν a))).smul continuous_const

theorem ph_nsmul (n : ℕ) (t : UnitAddCircle) : ph (n • t) = ph t ^ n := by
  induction n with
  | zero => simp [ph_zero]
  | succ n ih => rw [succ_nsmul, ph_add, ih, pow_succ]

theorem ph_neg (t : UnitAddCircle) : ph (-t) = (starRingEnd ℂ) (ph t) := by
  have h := ph_neg_mul t
  have h2 : (starRingEnd ℂ) (ph t) * ph t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ph]; norm_num
  exact mul_right_cancel₀ (ph_ne_zero t) (h.trans h2.symm)

/-- The Haar coefficient of the exponential with multiplier `z` per step. -/
noncomputable def haarCoeff (L : ℕ) (z : ℂ) : ℂ :=
  (L : ℂ)⁻¹ * ∑ v ∈ Finset.range L, haarSign L v * z ^ v

theorem sum_range_mod (L M : ℕ) (g : ℕ → X) :
    ∑ n ∈ Finset.range (L * M), g (n % L) = (M : ℂ) • ∑ u ∈ Finset.range L, g u := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range L, g ((L * M + x) % L) = ∑ u ∈ Finset.range L, g u :=
      Finset.sum_congr rfl fun x hx => by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hx)]
    rw [this]; push_cast; rw [add_smul, one_smul]

/-- The translation average of the Haar projections is a Fourier multiplier. -/
theorem average_haarDiff {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (h : UnitAddCircle) (ν : κ → ℤ)
    (v : κ → X) (x : UnitAddCircle) :
    ((L * M : ℕ) : ℂ)⁻¹ • ∑ n ∈ Finset.range (L * M),
        haarDiff L (fun m => trig ν v (x - n • h + m • h)) n =
      trig ν (fun a => ((‖haarCoeff L (ph (ν a • h))‖ ^ 2 : ℝ) : ℂ) • v a) x := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set z : κ → ℂ := fun a => ph (ν a • h) with hz
  have key : ∀ n, haarDiff L (fun m => trig ν v (x - n • h + m • h)) n =
      ∑ a, (haarSign L (n % L) * (starRingEnd ℂ) (z a) ^ (n % L) * haarCoeff L (z a)) •
        (ph (ν a • x) • v a) := by
    intro n
    have hpt : ∀ m, x - n • h + (L * (n / L) + m) • h = x + (m • h + -((n % L) • h)) := by
      intro m
      have : n • h = (L * (n / L)) • h + (n % L) • h := by
        rw [← add_nsmul, Nat.div_add_mod]
      rw [this, add_nsmul]; abel
    have hph : ∀ a m, ph (ν a • (x + (m • h + -((n % L) • h)))) =
        (starRingEnd ℂ) (z a) ^ (n % L) * z a ^ m * ph (ν a • x) := by
      intro a m
      rw [smul_add, smul_add, smul_neg, ph_add, ph_add, smul_comm (ν a) m, smul_comm (ν a) (n % L),
        ph_neg, ph_nsmul, ph_nsmul, map_pow]
      ring
    simp only [haarDiff, hpt, trig, hph, haarCoeff, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smul_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [key]
  rw [sum_range_mod L M fun u => ∑ a, (haarSign L u * (starRingEnd ℂ) (z a) ^ u *
    haarCoeff L (z a)) • (ph (ν a • x) • v a), Finset.sum_comm, smul_smul]
  have hc : ((L * M : ℕ) : ℂ)⁻¹ * (M : ℂ) = (L : ℂ)⁻¹ := by push_cast; field_simp
  rw [hc, trig, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul, smul_smul, smul_smul, smul_smul, ← Finset.sum_mul, ← mul_assoc]
  congr 1
  have hconj : (L : ℂ)⁻¹ * ∑ u ∈ Finset.range L, haarSign L u * (starRingEnd ℂ) (z a) ^ u =
      (starRingEnd ℂ) (haarCoeff L (z a)) := by
    simp only [haarCoeff, map_mul, map_inv₀, Complex.conj_natCast, map_sum, map_pow]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    unfold haarSign; split_ifs <;> simp
  rw [hconj, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hz]
  ring

/-- The closed form of the Haar coefficient. -/
theorem haarCoeff_mul {H : ℕ} (z : ℂ) :
    haarCoeff (2 * H) z * (((2 * H : ℕ) : ℂ) * (z - 1)) =
      (((2 * H : ℕ) : ℂ)⁻¹ * ((2 * H : ℕ) : ℂ)) * -(1 - z ^ H) ^ 2 := by
  have h1 : ∑ v ∈ Finset.range (2 * H), haarSign (2 * H) v * z ^ v =
      (1 - z ^ H) * ∑ v ∈ Finset.range H, z ^ v := by
    rw [two_mul, Finset.sum_range_add, sub_mul, one_mul, sub_eq_add_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_range] at hv
      rw [haarSign, ite_eq_left (by omega), one_mul]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [haarSign, ite_eq_right (by omega), pow_add]; ring
  have h2 := geom_sum_mul z H
  rw [haarCoeff, h1]
  linear_combination ((((2 * H : ℕ) : ℂ)⁻¹ * ((2 * H : ℕ) : ℂ)) * (1 - z ^ H)) * h2

theorem ph_coe (r : ℝ) (k : ℤ) :
    ph (k • ((r : ℝ) : UnitAddCircle)) = Complex.exp (2 * Real.pi * Complex.I * k * r) := by
  rw [← fourier_eq_ph, fourier_coe_apply]; congr 1; push_cast; ring

/-- The symbols of the averaged projections converge to `ψ(2^{-i} k)`. -/
theorem tendsto_haarCoeff (i : ℕ) (k : ℤ) :
    Tendsto (fun K : ℕ => ‖haarCoeff (2 ^ (K - i))
      (ph (k • (((1 / 2 ^ K : ℝ)) : UnitAddCircle)))‖ ^ 2) atTop
        (𝓝 (haarSymbol (k / 2 ^ i))) := by
  have hev : ∀ᶠ K : ℕ in atTop, i + 1 ≤ K := eventually_ge_atTop _
  by_cases hk : k = 0
  · subst hk
    rw [Int.cast_zero, zero_div, haarSymbol_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with K hK
    obtain ⟨m, hm⟩ : ∃ m, K - i = m + 1 := ⟨K - i - 1, by omega⟩
    have h0 : ∑ v ∈ Finset.range (2 * 2 ^ m), haarSign (2 * 2 ^ m) v = 0 := by
      rw [two_mul, Finset.sum_range_add]
      have a1 : ∑ v ∈ Finset.range (2 ^ m), haarSign (2 ^ m + 2 ^ m) v = 2 ^ m := by
        rw [Finset.sum_congr rfl fun v hv => by
          rw [haarSign, ite_eq_left (by rw [Finset.mem_range] at hv; omega)]]
        simp
      have a2 : ∑ v ∈ Finset.range (2 ^ m), haarSign (2 ^ m + 2 ^ m) (2 ^ m + v) = -2 ^ m := by
        rw [Finset.sum_congr rfl fun v hv => by rw [haarSign, ite_eq_right (by omega)]]
        simp
      rw [a1, a2]; ring
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    rw [hm, h1, haarCoeff]
    simp only [zero_smul, ph_zero, one_pow, mul_one, h0, mul_zero, norm_zero]
    norm_num
  -- nonzero frequency
  set t : ℝ := k / 2 ^ i with ht
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have ht0 : t ≠ 0 := by rw [ht]; positivity
  set w : ℂ := Complex.exp (Real.pi * Complex.I * t) with hw
  set c : ℂ := 2 * Real.pi * Complex.I * k with hc
  have hslope : Tendsto (fun K : ℕ => (2 ^ K : ℂ) * (Complex.exp (c * (1 / 2 ^ K : ℝ)) - 1))
      atTop (𝓝 c) := by
    have hd : HasDerivAt (fun x : ℝ => Complex.exp (c * x)) c 0 := by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
      simpa using h1.cexp
    have hseq : Tendsto (fun K : ℕ => (1 / 2 ^ K : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun K => ?_⟩
      · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)
      · exact (by positivity : (1 / 2 ^ K : ℝ) ≠ 0)
    refine ((hasDerivAt_iff_tendsto_slope.1 hd).comp hseq).congr fun K => ?_
    simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Complex.real_smul]
    push_cast
    rw [one_div, inv_inv]
  have hsl2 : Tendsto (fun K : ℕ => ((2 ^ (K - i) : ℕ) : ℂ) *
      (Complex.exp (c * (1 / 2 ^ K : ℝ)) - 1)) atTop (𝓝 (c / 2 ^ i)) := by
    refine (hslope.div_const (2 ^ i)).congr' ?_
    filter_upwards [hev] with K hK
    have : (2 : ℂ) ^ K = 2 ^ (K - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
    rw [this]; push_cast; field_simp
  have hc2 : c / 2 ^ i ≠ 0 := by
    rw [hc]
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero) this)
      (pow_ne_zero _ two_ne_zero)
  have hlim : Tendsto (fun K : ℕ => haarCoeff (2 ^ (K - i))
      (ph (k • (((1 / 2 ^ K : ℝ)) : UnitAddCircle)))) atTop
        (𝓝 (-(1 - w) ^ 2 / (c / 2 ^ i))) := by
    have h1 := (tendsto_const_nhds (x := -(1 - w) ^ 2)).div hsl2 hc2
    refine h1.congr' ?_
    filter_upwards [hev, hsl2.eventually_ne hc2] with K hK hne
    obtain ⟨m, hm⟩ : ∃ m, K - i = m + 1 := ⟨K - i - 1, by omega⟩
    rw [Pi.div_apply, div_eq_iff hne, ph_coe]
    have hH : (2 ^ (K - i) : ℕ) = 2 * 2 ^ m := by rw [hm, pow_succ, mul_comm]
    have hz : Complex.exp (2 * Real.pi * Complex.I * k * (1 / 2 ^ K : ℝ)) ^ (2 ^ m) = w := by
      rw [← Complex.exp_nat_mul, hw]
      congr 1
      have hK2 : (2 : ℂ) ^ K = 2 ^ i * (2 * 2 ^ m) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [ht]; push_cast; rw [hK2]; field_simp
    have h2 := haarCoeff_mul (H := 2 ^ m)
      (Complex.exp (2 * Real.pi * Complex.I * k * (1 / 2 ^ K : ℝ)))
    have hne2 : ((2 * 2 ^ m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * 2 ^ m ≠ 0)
    rw [hz, inv_mul_cancel₀ hne2, one_mul] at h2
    rw [hH, hc]
    exact h2.symm
  have h3 := (hlim.norm).pow 2
  refine h3.congr' (Eventually.of_forall fun _ => rfl) |>.trans (le_of_eq ?_)
  congr 1
  -- the value of the limit
  have hwn : ‖1 - w‖ ^ 2 = 4 * Real.sin (Real.pi * t / 2) ^ 2 := by
    have hwe : w = ⟨Real.cos (Real.pi * t), Real.sin (Real.pi * t)⟩ := by
      rw [hw, show (Real.pi : ℂ) * Complex.I * t = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      apply Complex.ext
      · exact Complex.exp_ofReal_mul_I_re _
      · exact Complex.exp_ofReal_mul_I_im _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwe]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    have h4 : Real.cos (Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t / 2) ^ 2 := by
      rw [show Real.pi * t = 2 * (Real.pi * t / 2) by ring, Real.cos_two_mul, Real.cos_sq']
      ring_nf
    have h5 := Real.sin_sq_add_cos_sq (Real.pi * t)
    nlinarith
  have hcn : ‖c / 2 ^ i‖ ^ 2 = 4 * Real.pi ^ 2 * t ^ 2 := by
    have : c / 2 ^ i = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      rw [hc, ht]; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [norm_div, norm_neg, norm_pow, div_pow, hcn, ← pow_mul, mul_comm 2 2, pow_mul, hwn, haarSymbol]
  have := Real.pi_ne_zero
  field_simp
  ring

variable {J : ℕ}

/-- The mixed norm in `L^p(Ω × 𝕋)` of a random sum of functions on the circle. -/
noncomputable def mixedNorm (p : ℝ≥0∞) (G : Fin J → UnitAddCircle → X) : ℝ≥0∞ :=
  eLpNorm (fun z : (Fin J → UnitAddCircle) × UnitAddCircle => randSum (fun i => G i z.2) z.1) p
    (volume.prod volume)

theorem continuous_mixed {G : Fin J → UnitAddCircle → X} (hG : ∀ i, Continuous (G i)) :
    Continuous fun z : (Fin J → UnitAddCircle) × UnitAddCircle =>
      randSum (fun i => G i z.2) z.1 := by
  unfold randSum
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_ph.comp ((continuous_apply i).comp continuous_fst)).smul
    ((hG i).comp continuous_snd)

theorem measurable_randNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {G : Fin J → UnitAddCircle → X} (hG : ∀ i, Continuous (G i)) :
    Measurable fun x => randNorm p (fun i => G i x) ^ p.toReal := by
  simp only [randNorm_rpow hp hp']
  exact ((continuous_mixed hG).eNorm.measurable.pow_const _).lintegral_prod_left'

theorem mixedNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {G : Fin J → UnitAddCircle → X}
    (hG : ∀ i, Continuous (G i)) :
    mixedNorm p G ^ p.toReal = ∫⁻ x, randNorm p (fun i => G i x) ^ p.toReal := by
  rw [mixedNorm, eLpNorm_rpow_eq hp hp' (continuous_mixed hG).aestronglyMeasurable,
    lintegral_prod_symm _ ((continuous_mixed hG).eNorm.measurable.pow_const _).aemeasurable]
  simp only [randNorm_rpow hp hp']

theorem randNorm_sum_le {ι σ : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset σ)
    (x : σ → ι → X) : randNorm p (fun i => ∑ k ∈ s, x k i) ≤ ∑ k ∈ s, randNorm p (x k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_of_eq (randNorm_zero (ι := ι) (X := X) p)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (randNorm_add_le hp (x a) _).trans (by gcongr)

/-- Averages over translations: a pointwise estimate between sums of translates integrates to an
estimate for the averages. -/
theorem lintegral_average_translates_le {N : ℕ} (hN : N ≠ 0) (h : UnitAddCircle)
    {R : ℕ → UnitAddCircle → ℝ≥0∞} (hR : ∀ n, Measurable (R n)) {Q : UnitAddCircle → ℝ≥0∞}
    (hQ : Measurable Q) (C : ℝ≥0∞)
    (hRQ : ∀ θ, ∑ n ∈ Finset.range N, R n θ ≤ C * ∑ n ∈ Finset.range N, Q (θ + n • h)) :
    ∫⁻ x, ∑ n ∈ Finset.range N, (N : ℝ≥0∞)⁻¹ * R n (x - n • h) ≤ C * ∫⁻ θ, Q θ := by
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hR' : ∀ n : ℕ, Measurable fun x => R n (x - n • h) := fun n =>
    (hR n).comp (measurable_id.sub_const _)
  have hQ' : ∀ n : ℕ, Measurable fun θ => Q (θ + n • h) := fun n =>
    hQ.comp (measurable_id.add_const _)
  calc _ = ∑ n ∈ Finset.range N, (N : ℝ≥0∞)⁻¹ * ∫⁻ θ, R n θ := by
        rw [lintegral_finsetSum _ fun n _ => (hR' n).const_mul _]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [lintegral_const_mul _ (hR' n)]
        congr 1
        exact lintegral_sub_right_eq_self (R n) (n • h)
    _ = (N : ℝ≥0∞)⁻¹ * ∫⁻ θ, ∑ n ∈ Finset.range N, R n θ := by
        rw [lintegral_finsetSum _ fun n _ => hR n, Finset.mul_sum]
    _ ≤ (N : ℝ≥0∞)⁻¹ * ∫⁻ θ, C * ∑ n ∈ Finset.range N, Q (θ + n • h) := by
        gcongr with θ
        exact hRQ θ
    _ = (N : ℝ≥0∞)⁻¹ * (C * ∑ n ∈ Finset.range N, ∫⁻ θ, Q θ) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun n _ => hQ' n),
          lintegral_finsetSum _ fun n _ => hQ' n]
        congr 2
        exact Finset.sum_congr rfl fun n _ => lintegral_add_right_eq_self Q (n • h)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm C, ← mul_assoc,
          ENNReal.inv_mul_cancel hN0 hNt, one_mul]

/-- The estimate for the averages over the translations by multiples of `2^{-K}`. -/
theorem HaarBound.discrete_mixedNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {B : ℝ≥0∞}
    (hB : HaarBound p X B) {J K : ℕ} (hK : J ≤ K) (ν : κ → ℤ) (v : κ → X) :
    mixedNorm p (fun (i : Fin J) => trig ν fun a =>
      ((‖haarCoeff (2 ^ (K - i)) (ph (ν a • (((1 / 2 ^ K : ℝ)) : UnitAddCircle)))‖ ^ 2 : ℝ) : ℂ) •
        v a) ≤ B * eLpNorm (trig ν v) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hr1 : 1 ≤ p.toReal := by
    have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp').2 hp
    simpa using this
  have hPc : Continuous (trig ν v) := continuous_trig ν v
  generalize (((1 / 2 ^ K : ℝ)) : UnitAddCircle) = h
  have hN : (2 ^ K : ℕ) ≠ 0 := by positivity
  have hN0 : ((2 ^ K : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN
  have hNt : ((2 ^ K : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hNe : ∀ i : Fin J, 2 ^ K = 2 ^ (K - (i : ℕ)) * 2 ^ (i : ℕ) := by
    intro i
    rw [← pow_add]; congr 1; have := i.2; omega
  have hFc : ∀ n (i : Fin J), Continuous fun θ =>
      haarDiff (2 ^ (K - (i : ℕ))) (fun m => trig ν v (θ + m • h)) n := by
    intro n i
    simp only [haarDiff]
    refine Continuous.const_smul (Continuous.const_smul
      (continuous_finsetSum _ fun v _ => Continuous.const_smul ?_ _) _) _
    exact hPc.comp (continuous_id.add continuous_const)
  have havg : ∀ (i : Fin J) x, trig ν (fun a =>
      ((‖haarCoeff (2 ^ (K - i)) (ph (ν a • h))‖ ^ 2 : ℝ) : ℂ) • v a) x =
        ∑ n ∈ Finset.range (2 ^ K), ((2 ^ K : ℕ) : ℂ)⁻¹ •
          haarDiff (2 ^ (K - (i : ℕ))) (fun m => trig ν v (x - n • h + m • h)) n := by
    intro i x
    rw [← average_haarDiff (by positivity : 0 < 2 ^ (K - (i : ℕ)))
      (by positivity : 0 < 2 ^ (i : ℕ)) h ν v x, ← hNe i, Finset.smul_sum]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → UnitAddCircle → Fin J → X, F = fun n θ (i : Fin J) =>
    haarDiff (2 ^ (K - (i : ℕ))) (fun m => trig ν v (θ + m • h)) n := ⟨_, rfl⟩
  have hFc' : ∀ n i, Continuous fun θ => F n θ i := by rw [hF]; exact hFc
  have havg' : ∀ (i : Fin J) x, trig ν (fun a =>
      ((‖haarCoeff (2 ^ (K - i)) (ph (ν a • h))‖ ^ 2 : ℝ) : ℂ) • v a) x =
        ∑ n ∈ Finset.range (2 ^ K), ((2 ^ K : ℕ) : ℂ)⁻¹ • F n (x - n • h) i := by
    rw [hF]; exact havg
  have hB' : ∀ θ, ∑ n ∈ Finset.range (2 ^ K), randNorm p (F n θ) ^ p.toReal ≤
      B ^ p.toReal * ∑ n ∈ Finset.range (2 ^ K), ‖trig ν v (θ + n • h)‖ₑ ^ p.toReal := by
    rw [hF]; exact fun θ => hB K J hK fun m => trig ν v (θ + m • h)
  clear havg hFc hF hB
  obtain ⟨N, hNK⟩ : ∃ N, N = 2 ^ K := ⟨_, rfl⟩
  rw [← hNK] at hN hN0 hNt havg' hB'
  have hen : ‖(N : ℂ)⁻¹‖ₑ = (N : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hN), ENNReal.ofReal_natCast]
  have hw : ∑ _n ∈ Finset.range N, (N : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.mul_inv_cancel hN0 hNt]
  rw [← ENNReal.rpow_le_rpow_iff hr, mixedNorm_rpow hp0 hp' fun i => continuous_trig _ _,
    ENNReal.mul_rpow_of_nonneg _ _ hr.le, eLpNorm_rpow_eq hp0 hp' hPc.aestronglyMeasurable]
  refine le_trans (lintegral_mono fun x => ?_) (lintegral_average_translates_le hN h
    (fun n => measurable_randNorm_rpow hp0 hp' (hFc' n))
    (hPc.eNorm.measurable.pow_const p.toReal) (B ^ p.toReal) hB')
  refine le_trans (ENNReal.rpow_le_rpow ?_ hr.le)
    (ENNReal.rpow_arith_mean_le_arith_mean_rpow (Finset.range N) (fun _ => (N : ℝ≥0∞)⁻¹)
      (fun n => randNorm p (F n (x - n • h))) hw hr1)
  simp only [havg']
  refine (randNorm_sum_le hp _ fun n i => (N : ℂ)⁻¹ • F n (x - n • h) i).trans
    (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
  rw [← hen]
  exact randNorm_smul p _ (F n (x - n • h))

/-- **Averaged square function estimate on the circle.** -/
theorem HaarBound.mixedNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {B : ℝ≥0∞}
    (hB : HaarBound p X B) (J : ℕ) (ν : κ → ℤ) (v : κ → X) :
    mixedNorm p (fun (i : Fin J) =>
        trig ν fun a => ((haarSymbol (ν a / 2 ^ (i : ℕ)) : ℝ) : ℂ) • v a) ≤
      B * eLpNorm (trig ν v) p volume := by
  have step := fun K (hK : J ≤ K) => hB.discrete_mixedNorm_le hp hp' hK ν v
  -- passage to the limit
  set f : ℕ → (Fin J → UnitAddCircle) × UnitAddCircle → X := fun K z =>
    randSum (fun i : Fin J => trig ν (fun a =>
      ((‖haarCoeff (2 ^ (K - i)) (ph (ν a • (((1 / 2 ^ K : ℝ)) : UnitAddCircle)))‖ ^ 2 : ℝ) : ℂ) •
        v a) z.2) z.1 with hf
  have hlim : ∀ z, Tendsto (fun K => f K z) atTop (𝓝 (randSum (fun i : Fin J => trig ν (fun a =>
      ((haarSymbol (ν a / 2 ^ (i : ℕ)) : ℝ) : ℂ) • v a) z.2) z.1)) := by
    intro z
    simp only [hf, randSum, trig]
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_smul
      (tendsto_finsetSum _ fun a _ => Tendsto.const_smul (Tendsto.smul_const ?_ _) _) _
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_haarCoeff i (ν a))
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := f)
    (fun K => (continuous_mixed fun i => continuous_trig _ _).aestronglyMeasurable) _
      (continuous_mixed fun i => continuous_trig _ _).aestronglyMeasurable
      (Eventually.of_forall hlim)).trans ?_
  exact liminf_le_of_frequently_le' ((eventually_ge_atTop J).mono fun K hK => step K hK).frequently

end RBoundAndMihlin
