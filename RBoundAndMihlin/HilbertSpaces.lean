import RBoundAndMihlin.UnionGeometry
import RBoundAndMihlin.SupNormCotypeObstruction
import RBoundAndMihlin.MultiplierTheorem

/-!
# Hilbert spaces and the exponent two

On a complex Hilbert space the two constants which enter the multiplier theorems, that of the
conjugation multiplier and that of the randomised dyadic martingale differences, are at most one for
the exponent `2`, and random bounds are uniform bounds.  This follows from orthogonality.  Hence for
`p = 2` the multiplier theorem has no hypotheses on the spaces.  The estimate obtained in this way is
weaker than Plancherel's theorem; it shows that the hypotheses of the general theorem are
satisfiable with finite constants.  A Hilbert space also has all types `p ≤ 2` and all finite cotypes
`q ≥ 2` with constant one, so that the union estimate holds there without type or cotype constants.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pythagoras' theorem for sums with orthonormal scalar functions as coefficients. -/
theorem lintegral_sq_of_orthonormal {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : ι → Ω → ℂ} (hc : ∀ i, Continuous (c i))
    (ho : ∀ i j, ∫ ω, (starRingEnd ℂ) (c i ω) * c j ω ∂μ = if i = j then 1 else 0) (w : ι → E) :
    ∫⁻ ω, ‖∑ i, c i ω • w i‖ₑ ^ 2 ∂μ = ∑ i, ‖w i‖ₑ ^ 2 := by
  have hF : Continuous fun ω => ∑ i, c i ω • w i :=
    continuous_finsetSum _ fun i _ => (hc i).smul continuous_const
  have hint : Integrable (fun ω => ‖∑ i, c i ω • w i‖ ^ 2) μ :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hself : ∀ z : E, ((‖z‖ ^ 2 : ℝ) : ℂ) = inner ℂ z z := fun z => by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h1 : ∀ ω, ((‖∑ i, c i ω • w i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (starRingEnd ℂ) (c i ω) * c j ω * inner ℂ (w i) (w j) := by
    intro ω
    rw [hself, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right]; ring
  have hci : ∀ i j, Integrable
      (fun ω => (starRingEnd ℂ) (c i ω) * c j ω * inner ℂ (w i) (w j)) μ := fun i j =>
    Continuous.integrable_of_hasCompactSupport
      (((Complex.continuous_conj.comp (hc i)).mul (hc j)).mul continuous_const)
      (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ ω, ‖∑ i, c i ω • w i‖ ^ 2 ∂μ = ∑ i, ‖w i‖ ^ 2 := by
    have h3 : ((∫ ω, ‖∑ i, c i ω • w i‖ ^ 2 ∂μ : ℝ) : ℂ) = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [h1]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci i j,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hci i j]
      simp only [integral_mul_const, ho, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      exact (hself (w i)).symm
    exact_mod_cast h3
  simp only [ofReal_norm_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _), h2,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]

/-- Orthogonality of the random signs in a Hilbert space. -/
theorem randNorm_two_sq {ι : Type*} [Fintype ι] (x : ι → E) :
    randNorm 2 x ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  classical
  have h := randNorm_rpow (p := 2) two_ne_zero ENNReal.ofNat_ne_top x
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
  rw [h]
  refine lintegral_sq_of_orthonormal (c := fun i (ω : ι → UnitAddCircle) => ph (ω i))
    (fun i => continuous_ph.comp (continuous_apply i)) (fun i j => ?_) x
  have h1 : ∀ ω : ι → UnitAddCircle,
      (starRingEnd ℂ) (ph (ω i)) * ph (ω j) = ph (ω j) * ph (-ω i) := fun ω => by
    rw [ph_neg, mul_comm]
  simp only [h1, integral_ph_mul, eq_comm]

/-- The norms of `ℓ^p` decrease in `p`. -/
theorem lpNorm_antitone {ι : Type*} [Fintype ι] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (a : ι → ℝ≥0∞) : (∑ i, a i ^ q) ^ (1 / q) ≤ (∑ i, a i ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  set S := (∑ i, a i ^ p) ^ (1 / p) with hS
  have hSp : S ^ p = ∑ i, a i ^ p := by
    rw [hS, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hle : ∀ i, a i ≤ S := fun i => by
    rw [← ENNReal.rpow_le_rpow_iff hp, hSp]
    exact Finset.single_le_sum (f := fun i => a i ^ p) (fun _ _ => zero_le) (Finset.mem_univ i)
  rw [← ENNReal.rpow_le_rpow_iff hq, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  calc ∑ i, a i ^ q ≤ ∑ i, a i ^ p * S ^ (q - p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show q = p + (q - p) by ring, ENNReal.rpow_add_of_nonneg _ _ hp.le (sub_nonneg.2 hpq),
          show p + (q - p) - p = q - p by ring]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow (hle i) (sub_nonneg.2 hpq)) _
    _ = S ^ q := by
        rw [← Finset.sum_mul, ← hSp, ← ENNReal.rpow_add_of_nonneg _ _ hp.le (sub_nonneg.2 hpq)]
        congr 1; ring

theorem randNorm_two_eq {ι : Type*} [Fintype ι] (x : ι → E) :
    randNorm 2 x = (∑ i, ‖x i‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  simp only [ENNReal.rpow_ofNat]
  rw [← randNorm_two_sq, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

/-- A Hilbert space has every type `p ≤ 2`, with constant `1`. -/
theorem typeBy_hilbert {p : ℝ≥0∞} (hp : p ≠ 0) (hp2 : p ≤ 2) : TypeBy p E 1 := by
  intro n y
  have hpt : p ≠ ⊤ := (hp2.trans_lt ENNReal.ofNat_lt_top).ne
  have h : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  rw [one_mul]
  exact ((randNorm_mono_exponent hp2 y).trans (randNorm_two_eq y).le).trans
    (lpNorm_antitone (ENNReal.toReal_pos hp hpt) h _)

/-- A Hilbert space has every finite cotype `q ≥ 2`, with constant `1`. -/
theorem cotypeBy_hilbert {q : ℝ≥0∞} (hq : 2 ≤ q) (hqt : q ≠ ⊤) : CotypeBy q E 1 := by
  intro n x
  have h : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
  rw [one_mul]
  exact (lpNorm_antitone two_pos h _).trans
    ((randNorm_two_eq x).ge.trans (randNorm_mono_exponent hq x))

/-- The square of the `L²` norm of a continuous function on the circle. -/
theorem eLpNorm_two_sq {F : Type*} [NormedAddCommGroup F] {f : UnitAddCircle → F}
    (hf : Continuous f) : eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := eLpNorm_rpow_eq (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (μ := (volume : Measure UnitAddCircle)) hf.aestronglyMeasurable
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using h

theorem le_of_sq_le_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (ENNReal.rpow_le_rpow_iff (z := 2) two_pos).1 (by simpa only [ENNReal.rpow_ofNat] using h)

/-- **Parseval's identity** for trigonometric polynomials, whose frequencies may be repeated. -/
theorem eLpNorm_trig_two_sq {κ : Type*} [Fintype κ] (ν : κ → ℤ) (v : κ → E) :
    eLpNorm (trig ν v) 2 volume ^ 2 =
      ∑ k ∈ Finset.univ.image ν, ‖∑ a with ν a = k, v a‖ₑ ^ 2 := by
  classical
  have h1 : ∀ x, trig ν v x = ∑ k : Finset.univ.image ν,
      ph ((k : ℤ) • x) • ∑ a with ν a = (k : ℤ), v a := by
    intro x
    rw [Finset.sum_coe_sort (Finset.univ.image ν) fun k => ph (k • x) • ∑ a with ν a = k, v a,
      trig, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image ν) (g := ν)
        fun a _ => Finset.mem_image_of_mem ν (Finset.mem_univ a)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  rw [eLpNorm_two_sq (continuous_trig ν v)]
  simp only [h1]
  rw [lintegral_sq_of_orthonormal
    (c := fun (k : Finset.univ.image ν) (x : UnitAddCircle) => ph ((k : ℤ) • x))
    (fun k => continuous_ph.comp (continuous_zsmul (k : ℤ))) fun i j => ?_]
  · exact Finset.sum_coe_sort (Finset.univ.image ν) fun k => ‖∑ a with ν a = k, v a‖ₑ ^ 2
  · have h2 : ∀ x : UnitAddCircle, (starRingEnd ℂ) (ph ((i : ℤ) • x)) * ph ((j : ℤ) • x) =
        ph (((j : ℤ) - i) • x) := fun x => by
      rw [← ph_neg, ← ph_add]
      congr 1
      rw [sub_smul]; abel
    simp only [h2, integral_char]
    by_cases h : i = j
    · subst h; simp
    · have h3 : (j : ℤ) - i ≠ 0 := fun h3 => h (Subtype.ext (by omega))
      rw [ite_eq_right h, ite_eq_right h3]

/-- For the exponent `2` the conjugation multiplier on a Hilbert space is a contraction. -/
theorem signBound_two : SignBound 2 E 1 := by
  classical
  intro n ν v
  rw [one_mul]
  refine le_of_sq_le_sq ?_
  rw [eLpNorm_trig_two_sq, eLpNorm_trig_two_sq]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : ∑ a with ν a = k, ((ν a).sign : ℂ) • v a =
      ((k.sign : ℤ) : ℂ) • ∑ a with ν a = k, v a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.1 ha).2]
  have h2 : ‖((k.sign : ℤ) : ℂ)‖ ≤ 1 := by
    rcases Int.sign_trichotomy k with h | h | h <;> simp [h]
  rw [h1, ofReal_norm_sq, ofReal_norm_sq, norm_smul]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
  exact mul_le_of_le_one_left (norm_nonneg _) h2

theorem sum_range_div {L : ℕ} (hL : 0 < L) (M : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.range (L * M), g (n / L) = L * ∑ a ∈ Finset.range M, g a := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h : ∑ x ∈ Finset.range L, g ((L * M + x) / L) = L * g M := by
      have h1 : ∀ x ∈ Finset.range L, g ((L * M + x) / L) = g M := fun x hx => by
        rw [Nat.mul_add_div hL, Nat.div_eq_of_lt (Finset.mem_range.1 hx), add_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Nat.mul_succ, Finset.sum_range_add, ih, h, Finset.sum_range_succ, mul_add]

theorem sum_range_pairs (M : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.range (2 * M), g m = ∑ a ∈ Finset.range M, (g (2 * a) + g (2 * a + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- One step of the dyadic decomposition: the Haar projection is orthogonal to the average. -/
theorem sum_haarDiff_sq_add {L : ℕ} (hL : 0 < L) (M : ℕ) (F : ℕ → E) :
    ∑ n ∈ Finset.range (2 * L * M), ‖haarDiff (2 * L) F n‖ ^ 2 +
        ∑ n ∈ Finset.range (2 * L * M), ‖blockAverage (2 * L) F n‖ ^ 2 =
      ∑ n ∈ Finset.range (2 * L * M), ‖blockAverage L F n‖ ^ 2 := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → E, G = fun a => (L : ℂ)⁻¹ • ∑ v ∈ Finset.range L, F (L * a + v) :=
    ⟨_, rfl⟩
  have hhalf : ((2 * L : ℕ) : ℂ)⁻¹ = 2⁻¹ * (L : ℂ)⁻¹ := by push_cast; rw [mul_inv]
  have e0 : ∀ a, ∑ v ∈ Finset.range L, F (2 * L * a + v) =
      ∑ v ∈ Finset.range L, F (L * (2 * a) + v) := fun a =>
    Finset.sum_congr rfl fun v _ => by congr 1; ring
  have e1 : ∀ a, ∑ v ∈ Finset.range L, F (2 * L * a + (L + v)) =
      ∑ v ∈ Finset.range L, F (L * (2 * a + 1) + v) := fun a =>
    Finset.sum_congr rfl fun v _ => by congr 1; ring
  have h1 : ∀ n, blockAverage L F n = G (n / L) := fun n => by rw [hG]; rfl
  have h2 : ∀ n, blockAverage (2 * L) F n =
      (2⁻¹ : ℂ) • (G (2 * (n / (2 * L))) + G (2 * (n / (2 * L)) + 1)) := fun n => by
    rw [hG, blockAverage, hhalf, two_mul L, Finset.sum_range_add, ← two_mul, e0, e1, mul_smul,
      smul_add ((L : ℂ)⁻¹)]
  have h3 : ∀ n, haarDiff (2 * L) F n = haarSign (2 * L) (n % (2 * L)) •
      ((2⁻¹ : ℂ) • (G (2 * (n / (2 * L))) - G (2 * (n / (2 * L)) + 1))) := fun n => by
    have h4 : ∀ a, ∑ v ∈ Finset.range (2 * L), haarSign (2 * L) v • F (2 * L * a + v) =
        ∑ v ∈ Finset.range L, F (2 * L * a + v) - ∑ v ∈ Finset.range L, F (2 * L * a + (L + v)) := by
      intro a
      rw [show Finset.range (2 * L) = Finset.range (L + L) by rw [two_mul], Finset.sum_range_add,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.mem_range] at hv
        rw [haarSign, ite_eq_left (by omega), one_smul]
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [haarSign, ite_eq_right (by omega), neg_one_smul]
    rw [hG, haarDiff, hhalf, h4, e0, e1, mul_smul, smul_sub ((L : ℂ)⁻¹)]
  have hs : ∀ L v, ‖haarSign L v‖ = 1 := fun L v => by unfold haarSign; split_ifs <;> simp
  have hp : ∀ a, ‖(2⁻¹ : ℂ) • (G (2 * a) - G (2 * a + 1))‖ ^ 2 +
      ‖(2⁻¹ : ℂ) • (G (2 * a) + G (2 * a + 1))‖ ^ 2 =
        2⁻¹ * (‖G (2 * a)‖ ^ 2 + ‖G (2 * a + 1)‖ ^ 2) := by
    intro a
    have h5 := parallelogram_law_with_norm ℂ (G (2 * a)) (G (2 * a + 1))
    have h6 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
    rw [norm_smul, norm_smul, h6]
    nlinarith [h5]
  simp only [h1, h2, h3, norm_smul (haarSign _ _), hs, one_mul]
  rw [sum_range_div (by omega : 0 < 2 * L) M
      fun a => ‖(2⁻¹ : ℂ) • (G (2 * a) - G (2 * a + 1))‖ ^ 2,
    sum_range_div (by omega : 0 < 2 * L) M
      fun a => ‖(2⁻¹ : ℂ) • (G (2 * a) + G (2 * a + 1))‖ ^ 2,
    ← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => hp a, ← Finset.mul_sum,
    show 2 * L * M = L * (2 * M) by ring, sum_range_div hL (2 * M) fun m => ‖G m‖ ^ 2,
    sum_range_pairs]
  push_cast; ring

/-- Bessel's inequality for the Haar projections. -/
theorem sum_haarDiff_sq_le {K J : ℕ} (hJ : J ≤ K) (F : ℕ → E) :
    ∑ i ∈ Finset.range J, ∑ n ∈ Finset.range (2 ^ K), ‖haarDiff (2 ^ (K - i)) F n‖ ^ 2 ≤
      ∑ n ∈ Finset.range (2 ^ K), ‖F n‖ ^ 2 := by
  have key : ∀ I, I ≤ K →
      ∑ i ∈ Finset.range I, ∑ n ∈ Finset.range (2 ^ K), ‖haarDiff (2 ^ (K - i)) F n‖ ^ 2 +
        ∑ n ∈ Finset.range (2 ^ K), ‖blockAverage (2 ^ K) F n‖ ^ 2 =
      ∑ n ∈ Finset.range (2 ^ K), ‖blockAverage (2 ^ (K - I)) F n‖ ^ 2 := by
    intro I
    induction I with
    | zero => intro _; simp
    | succ I ih =>
      intro hI
      have h1 : 2 ^ (K - I) = 2 * 2 ^ (K - (I + 1)) := by
        rw [← pow_succ']; congr 1; omega
      have h2 : 2 ^ K = 2 * 2 ^ (K - (I + 1)) * 2 ^ I := by
        rw [← h1, ← pow_add]; congr 1; omega
      have h3 := sum_haarDiff_sq_add (by positivity : 0 < 2 ^ (K - (I + 1))) (2 ^ I) F
      rw [← h2, ← h1] at h3
      rw [Finset.sum_range_succ, add_right_comm, ih (by omega), ← h3, add_comm]
  have h0 : ∀ n, blockAverage (2 ^ (K - K)) F n = F n := fun n => by simp [blockAverage]
  have h1 := key K le_rfl
  simp only [h0] at h1
  rw [← h1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hJ)
    fun i _ _ => Finset.sum_nonneg fun n _ => sq_nonneg _) ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => sq_nonneg _)

/-- For the exponent `2` the constant of the randomised dyadic martingale differences on a Hilbert
space is one. -/
theorem haarBound_two : HaarBound 2 E 1 := by
  intro K J hJ F
  have h : ∀ n, randNorm 2 (fun i : Fin J => haarDiff (2 ^ (K - i)) F n) ^ 2 =
      ENNReal.ofReal (∑ i ∈ Finset.range J, ‖haarDiff (2 ^ (K - i)) F n‖ ^ 2) := by
    intro n
    rw [randNorm_two_sq, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
      ← Fin.sum_univ_eq_sum_range
        (fun i => ENNReal.ofReal (‖haarDiff (2 ^ (K - i)) F n‖ ^ 2)) J]
    simp only [ofReal_norm_sq]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_pow, one_mul, h, ofReal_norm_sq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => Finset.sum_nonneg fun i _ => sq_nonneg _,
    ← ENNReal.ofReal_sum_of_nonneg fun n _ => sq_nonneg _, Finset.sum_comm]
  exact ENNReal.ofReal_le_ofReal (sum_haarDiff_sq_le hJ F)

/-- The same for the dual of a Hilbert space. -/
theorem haarBound_two_dual [CompleteSpace E] : HaarBound 2 (StrongDual ℂ E) 1 := by
  have hp : ∀ f g : StrongDual ℂ E,
      ‖f + g‖ * ‖f + g‖ + ‖f - g‖ * ‖f - g‖ = 2 * (‖f‖ * ‖f‖ + ‖g‖ * ‖g‖) := by
    intro f g
    have h := parallelogram_law_with_norm ℂ ((InnerProductSpace.toDual ℂ E).symm f)
      ((InnerProductSpace.toDual ℂ E).symm g)
    rw [← map_add, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
    simpa only [sq] using h
  let := InnerProductSpace.ofNorm ℂ hp
  exact haarBound_two (E := StrongDual ℂ E)

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- The union estimate with equal moments for families of operators with values in a Hilbert space,
where the constant of type is `1`. The index type is arbitrary. -/
theorem rBoundBy_iUnion_hilbert {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp2 : p ≤ 2) {K : Type*} {𝒯 : K → Set (X →L[ℂ] E)} {ρ : K → ℝ≥0∞}
    (h𝒯 : ∀ k, RBoundBy p p (𝒯 k) (ρ k)) :
    RBoundBy p p (⋃ k, 𝒯 k) ((∑' k, ρ k ^ p.toReal) ^ (1 / p.toReal)) := by
  simpa only [one_mul] using rBoundBy_iUnion_top hp (hp2.trans_lt ENNReal.ofNat_lt_top).ne
    (typeBy_hilbert (zero_lt_one.trans_le hp).ne' hp2) h𝒯

/-- Between Hilbert spaces a uniform bound is a random bound for the exponent `2`. -/
theorem rBoundBy_two_of_norm_le {𝒯 : Set (E →L[ℂ] E')} {M : ℝ≥0∞} (h : ∀ T ∈ 𝒯, ‖T‖ₑ ≤ M) :
    RBoundBy 2 2 𝒯 M := by
  intro n T x hT
  refine le_of_sq_le_sq ?_
  rw [mul_pow, randNorm_two_sq, randNorm_two_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  have h1 : ‖T i (x i)‖ₑ ≤ M * ‖x i‖ₑ := by
    refine ((T i).le_opENorm (x i)).trans ?_
    gcongr
    exact h _ (hT i)
  gcongr

/-- **The multiplier theorem on Hilbert spaces for the exponent two**, without hypotheses on the
constants: `mihlin` with `h = B = B' = 1`. -/
theorem mihlin_hilbert [CompleteSpace E'] {m : ℤ → E →L[ℂ] E'} {M : ℝ≥0∞}
    (h1 : ∀ k : ℤ, k ≠ 0 → ‖m k‖ₑ ≤ M)
    (h2 : ∀ k : ℤ, 0 < k → ‖(k : ℝ) • (m (k + 1) - m k)‖ₑ ≤ M)
    (h3 : ∀ k : ℤ, 0 < k → ‖(k : ℝ) • (m (-(k + 1)) - m (-k))‖ₑ ≤ M)
    {κ : Type*} [Fintype κ] (ν : κ → ℤ) (v : κ → E) :
    eLpNorm (trig ν fun a => m (ν a) (v a)) 2 volume ≤
      (ENNReal.ofReal (22.2 * (1 + Real.log 2)) * M + ‖m 0‖ₑ) *
        eLpNorm (trig ν v) 2 volume := by
  have e : ENNReal.ofReal 2 = 2 := by simp
  have h := mihlin (p := 2) (q := 2) (h := 1) (B := 1) (B' := 1) (M := M) (m := m)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (by rw [e]; exact Or.inl signBound_two) (by rw [e]; exact haarBound_two)
    (by rw [e]; exact haarBound_two_dual)
    (by
      rw [e]
      refine rBoundBy_two_of_norm_le ?_
      rintro T ⟨k, hk, rfl | rfl | rfl | rfl⟩
      · exact h1 k hk.ne'
      · exact h1 (-k) (by omega)
      · exact h2 k hk
      · exact h3 k hk) ν v
  rw [e] at h
  simpa only [one_mul] using h

/-- The scalar case: `X = Y = ℂ`, `p = 2`. -/
theorem mihlin_complex {m : ℤ → ℂ} {M : ℝ} (h1 : ∀ k : ℤ, k ≠ 0 → ‖m k‖ ≤ M)
    (h2 : ∀ k : ℤ, 0 < k → k * ‖m (k + 1) - m k‖ ≤ M)
    (h3 : ∀ k : ℤ, 0 < k → k * ‖m (-(k + 1)) - m (-k)‖ ≤ M)
    {κ : Type*} [Fintype κ] (ν : κ → ℤ) (v : κ → ℂ) :
    eLpNorm (trig ν fun a => m (ν a) * v a) 2 volume ≤
      ENNReal.ofReal (22.2 * (1 + Real.log 2) * M + ‖m 0‖) * eLpNorm (trig ν v) 2 volume := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h1 1 one_ne_zero)
  have hn : ∀ c : ℂ, ‖c • ContinuousLinearMap.id ℂ ℂ‖ = ‖c‖ := fun c => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
  have hd : ∀ k : ℤ, 0 < k → ∀ b c : ℂ, k * ‖b - c‖ ≤ M →
      ‖(k : ℝ) • (b • ContinuousLinearMap.id ℂ ℂ - c • ContinuousLinearMap.id ℂ ℂ)‖ₑ ≤
        ENNReal.ofReal M := by
    intro k hk b c hbc
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← ofReal_norm, ← sub_smul, norm_smul, hn, Real.norm_of_nonneg hk'.le]
    exact ENNReal.ofReal_le_ofReal hbc
  have h := mihlin_hilbert (m := fun k => m k • ContinuousLinearMap.id ℂ ℂ)
    (M := ENNReal.ofReal M)
    (fun k hk => by rw [← ofReal_norm, hn]; exact ENNReal.ofReal_le_ofReal (h1 k hk))
    (fun k hk => hd k hk _ _ (h2 k hk)) (fun k hk => hd k hk _ _ (h3 k hk)) ν v
  have hlog : 0 ≤ 22.2 * (1 + Real.log 2) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  rw [← ofReal_norm, hn, ← ENNReal.ofReal_mul hlog,
    ← ENNReal.ofReal_add (mul_nonneg hlog hM) (norm_nonneg _)] at h
  exact h

end RBoundAndMihlin
