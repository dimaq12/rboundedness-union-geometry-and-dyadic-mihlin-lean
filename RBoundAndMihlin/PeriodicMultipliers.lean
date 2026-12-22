import RBoundAndMihlin.HaarAveraging

/-!
# Operator-valued multipliers on the circle

Marcinkiewicz-Mihlin multipliers in the bilinear form, with an explicit constant, and the
necessity of random boundedness.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {κ σ : Type*} [Fintype κ] [Fintype σ] {J : ℕ}

/-! ### Mixed norms -/

theorem mixedNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {G H : Fin J → UnitAddCircle → X}
    :
    mixedNorm p (fun i x => G i x + H i x) ≤ mixedNorm p G + mixedNorm p H := by
  have h : (fun z : (Fin J → UnitAddCircle) × UnitAddCircle =>
      randSum (fun i => G i z.2 + H i z.2) z.1) =
      (fun z => randSum (fun i => G i z.2) z.1) + fun z => randSum (fun i => H i z.2) z.1 := by
    funext z; simp [randSum, Finset.sum_add_distrib]
  rw [mixedNorm, h]
  exact eLpNorm_add_le hp

theorem mixedNorm_smul (p : ℝ≥0∞) (c : ℂ) (G : Fin J → UnitAddCircle → X) :
    mixedNorm p (fun i x => c • G i x) = ‖c‖ₑ * mixedNorm p G := by
  have h : (fun z : (Fin J → UnitAddCircle) × UnitAddCircle =>
      randSum (fun i => c • G i z.2) z.1) = c • fun z => randSum (fun i => G i z.2) z.1 := by
    funext z; simp [randSum, Finset.smul_sum, smul_comm c]
  rw [mixedNorm, h, eLpNorm_const_smul, mixedNorm]

theorem mixedNorm_congr_fibre {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {G : Fin J → UnitAddCircle → X} {H : Fin J → UnitAddCircle → Y} (hG : ∀ i, Continuous (G i))
    (hH : ∀ i, Continuous (H i)) {C : ℝ≥0∞}
    (h : ∀ x, randNorm p (fun i => G i x) ≤ C * randNorm p fun i => H i x) :
    mixedNorm p G ≤ C * mixedNorm p H :=
  eLpNorm_prod_mono_left hp hp' (continuous_mixed hG).stronglyMeasurable
    (continuous_mixed hH).stronglyMeasurable h

theorem continuous_char (k : ℤ) : Continuous fun x : UnitAddCircle => ph (k • x) :=
  continuous_ph.comp (continuous_zsmul k)

/-- Modulations are absorbed by the random signs. -/
theorem mixedNorm_modulate {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (s : Fin J → ℤ)
    {G : Fin J → UnitAddCircle → X} (hG : ∀ i, Continuous (G i)) :
    mixedNorm p (fun i x => ph (s i • x) • G i x) = mixedNorm p G := by
  have hc : ∀ i, Continuous fun x => ph (s i • x) • G i x := fun i =>
    (continuous_char (s i)).smul (hG i)
  have h : ∀ x, randNorm p (fun i => ph (s i • x) • G i x) = randNorm p fun i => G i x :=
    fun x => randNorm_phase p (fun i => s i • x) fun i => G i x
  refine le_antisymm ?_ ?_
  · simpa using mixedNorm_congr_fibre hp hp' hc hG (C := 1) fun x => by rw [h x, one_mul]
  · simpa using mixedNorm_congr_fibre hp hp' hG hc (C := 1) fun x => by rw [h x, one_mul]

/-- The doubling map preserves mixed norms. -/
theorem mixedNorm_double {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {G : Fin J → UnitAddCircle → X} (hG : ∀ i, Continuous (G i)) :
    mixedNorm p (fun i x => G i ((2 : ℤ) • x)) = mixedNorm p G := by
  have hP : p.toReal ≠ 0 := (ENNReal.toReal_pos hp hp').ne'
  have hc : ∀ i, Continuous fun x => G i ((2 : ℤ) • x) := fun i =>
    (hG i).comp (continuous_zsmul 2)
  have hm : MeasurePreserving (fun x : UnitAddCircle => (2 : ℤ) • x) volume volume :=
    (AddCircle.ergodic_zsmul (T := (1 : ℝ)) (n := 2) (by norm_num)).toMeasurePreserving
  refine ENNReal.rpow_left_injective hP ?_
  simp only
  rw [mixedNorm_rpow hp hp' hc, mixedNorm_rpow hp hp' hG]
  exact hm.lintegral_comp (measurable_randNorm_rpow hp hp' hG)

/-! ### Interval projections -/

/-- `h` bounds the periodic conjugation multiplier `sgn` on `X`-valued trigonometric polynomials
in `L^p`. -/
def SignBound (p : ℝ≥0∞) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (h : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℤ) (v : Fin n → X),
    eLpNorm (trig ν fun a => ((ν a).sign : ℂ) • v a) p volume ≤ h * eLpNorm (trig ν v) p volume

theorem trig_reindex {ι : Type*} [Fintype ι] (e : ι ≃ κ) (ν : κ → ℤ) (v : κ → X) :
    trig (fun i => ν (e i)) (fun i => v (e i)) = trig ν v := by
  funext x; exact e.sum_comp fun a => ph (ν a • x) • v a

theorem SignBound.fintype {p h : ℝ≥0∞} (hX : SignBound p X h) (ν : κ → ℤ) (v : κ → X) :
    eLpNorm (trig ν fun a => ((ν a).sign : ℂ) • v a) p volume ≤
      h * eLpNorm (trig ν v) p volume := by
  have e := (Fintype.equivFin κ).symm
  rw [← trig_reindex e ν v, ← trig_reindex e ν fun a => ((ν a).sign : ℂ) • v a]
  exact hX _ (fun i => ν (e i)) fun i => v (e i)

theorem SignBound.mixed {p h : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (hX : SignBound p X h)
    (ν : Fin J → κ → ℤ) (u : Fin J → κ → X) :
    mixedNorm p (fun i => trig (ν i) fun a => ((ν i a).sign : ℂ) • u i a) ≤
      h * mixedNorm p fun i => trig (ν i) (u i) := by
  have hflat : ∀ (ω : Fin J → UnitAddCircle) (u : Fin J → κ → X) (x : UnitAddCircle),
      randSum (fun i => trig (ν i) (u i) x) ω =
        trig (fun b : Fin J × κ => ν b.1 b.2) (fun b => ph (ω b.1) • u b.1 b.2) x := by
    intro ω u x
    simp only [randSum, trig, Finset.smul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  refine eLpNorm_prod_mono hp hp' (continuous_mixed fun i => continuous_trig _ _).stronglyMeasurable
    (continuous_mixed fun i => continuous_trig _ _).stronglyMeasurable fun ω => ?_
  simp only [hflat]
  have e : (fun b : Fin J × κ => ph (ω b.1) • (((ν b.1 b.2).sign : ℂ) • u b.1 b.2)) =
      fun b => ((ν b.1 b.2).sign : ℂ) • (ph (ω b.1) • u b.1 b.2) :=
    funext fun b => smul_comm _ _ _
  change eLpNorm (trig (fun b : Fin J × κ => ν b.1 b.2)
    fun b => ph (ω b.1) • (((ν b.1 b.2).sign : ℂ) • u b.1 b.2)) p volume ≤ _
  rw [e]
  exact hX.fintype (fun b : Fin J × κ => ν b.1 b.2) fun b => ph (ω b.1) • u b.1 b.2

theorem trig_modulate (ν : κ → ℤ) (v : κ → X) (s : ℤ) (x : UnitAddCircle) :
    trig (fun a => 2 * ν a - s) v x = ph ((-s) • x) • trig ν v ((2 : ℤ) • x) := by
  simp only [trig, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ph_add]
  congr 2
  rw [← add_smul]; congr 1; ring

/-- Shifted sign multipliers, with a different odd shift in each term. -/
theorem SignBound.shifted {p h : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (hX : SignBound p X h)
    (ν : κ → ℤ) (s : Fin J → ℤ) (u : Fin J → κ → X) :
    mixedNorm p (fun i => trig ν fun a => ((2 * ν a - s i).sign : ℂ) • u i a) ≤
      h * mixedNorm p fun i => trig ν (u i) := by
  have key : ∀ u : Fin J → κ → X, mixedNorm p (fun i => trig (fun a => 2 * ν a - s i) (u i)) =
      mixedNorm p fun i => trig ν (u i) := by
    intro u
    have h1 : (fun i => trig (fun a => 2 * ν a - s i) (u i)) =
        fun i x => ph ((-s i) • x) • trig ν (u i) ((2 : ℤ) • x) := by
      funext i x; exact trig_modulate ν (u i) (s i) x
    rw [h1, mixedNorm_modulate hp hp' (fun i => -s i)
      (G := fun i x => trig ν (u i) ((2 : ℤ) • x)) (fun i => (continuous_trig ν (u i)).comp (continuous_zsmul 2)),
      mixedNorm_double hp hp' fun i => continuous_trig ν (u i)]
  have := hX.mixed hp hp' (fun i a => 2 * ν a - s i) u
  rwa [key, key] at this

/-- Projections onto frequency intervals, a different one in each term, cost only the constant of
the conjugation multiplier. -/
theorem SignBound.interval {p h : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hX : SignBound p X h)
    (ν : κ → ℤ) (l r : Fin J → ℤ) (hlr : ∀ i, l i ≤ r i + 1) (u : Fin J → κ → X) :
    mixedNorm p (fun i => trig ν fun a => if l i ≤ ν a ∧ ν a ≤ r i then u i a else 0) ≤
      h * mixedNorm p fun i => trig ν (u i) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hsplit : (fun i => trig ν fun a => if l i ≤ ν a ∧ ν a ≤ r i then u i a else 0) =
      fun i x => (1 / 2 : ℂ) • (trig ν (fun a => ((2 * ν a - (2 * l i - 1)).sign : ℂ) • u i a) x +
        (-1 : ℂ) • trig ν (fun a => ((2 * ν a - (2 * r i + 1)).sign : ℂ) • u i a) x) := by
    funext i x
    simp only [trig, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hi := hlr i
    by_cases h1 : l i ≤ ν a
    · have e1 : (2 * ν a - (2 * l i - 1)).sign = 1 := Int.sign_eq_one_of_pos (by omega)
      by_cases h2 : ν a ≤ r i
      · have e2 : (2 * ν a - (2 * r i + 1)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
        rw [ite_eq_left ⟨h1, h2⟩, e1, e2]; push_cast; module
      · have e2 : (2 * ν a - (2 * r i + 1)).sign = 1 := Int.sign_eq_one_of_pos (by omega)
        rw [ite_eq_right (fun h => h2 h.2), e1, e2]; push_cast; module
    · have e1 : (2 * ν a - (2 * l i - 1)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
      have e2 : (2 * ν a - (2 * r i + 1)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
      rw [ite_eq_right (fun h => h1 h.1), e1, e2]; push_cast; module
  have hhalf : ‖(1 / 2 : ℂ)‖ₑ * (2 : ℝ≥0∞) = 1 := by
    have e : (2 : ℝ≥0∞) = ‖(2 : ℂ)‖ₑ := by rw [← ofReal_norm]; simp
    rw [e, ← eNorm_mul]; norm_num
  have hneg : ‖(-1 : ℂ)‖ₑ = 1 := by rw [← ofReal_norm]; simp
  rw [hsplit, mixedNorm_smul p (1 / 2 : ℂ)]
  calc _ ≤ ‖(1 / 2 : ℂ)‖ₑ * (h * mixedNorm p (fun i => trig ν (u i)) +
          h * mixedNorm p (fun i => trig ν (u i))) := by
        gcongr
        refine (mixedNorm_add_le hp).trans ?_
        rw [mixedNorm_smul, hneg, one_mul]
        exact add_le_add (hX.shifted hp0 hp' ν (fun i => 2 * l i - 1) u)
          (hX.shifted hp0 hp' ν (fun i => 2 * r i + 1) u)
    _ = ‖(1 / 2 : ℂ)‖ₑ * 2 * (h * mixedNorm p fun i => trig ν (u i)) := by ring
    _ = _ := by rw [hhalf, one_mul]

/-! ### Step functions on dyadic blocks -/

/-- Operator-valued step functions `k ↦ 1_{l ≤ k ≤ hi} T` with `lo ≤ l` and `T ∈ 𝒯`. -/
def stepFamily (lo hi : ℤ) (𝒯 : Set (X →L[ℂ] Y)) : Set (ℤ → X →L[ℂ] Y) :=
  {N | ∃ l, ∃ T ∈ 𝒯, lo ≤ l ∧ l ≤ hi + 1 ∧ N = fun k => if l ≤ k ∧ k ≤ hi then T else 0}

theorem zero_mem_stepFamily {lo hi : ℤ} (h : lo ≤ hi + 1) {𝒯 : Set (X →L[ℂ] Y)}
    (hne : 𝒯.Nonempty) : (0 : ℤ → X →L[ℂ] Y) ∈ stepFamily lo hi 𝒯 := by
  obtain ⟨T, hT⟩ := hne
  refine ⟨hi + 1, T, hT, h, le_rfl, ?_⟩
  funext k
  rw [ite_eq_right (by omega)]; rfl

/-- `z = c y` with `y` in the convex set `K`. -/
theorem smul_mem_add {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} (hK : Convex ℝ K)
    (h0 : (0 : V) ∈ K) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) : ∃ z ∈ K, a • x + b • y = c • z := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    exact ⟨0, h0, by simp [ha', hb']⟩
  · have hc0 : 0 < c := h.trans_le hc
    refine ⟨(a / c) • x + (b / c) • y + (1 - a / c - b / c) • (0 : V), ?_, ?_⟩
    · have h1 := hK.sum_mem (t := Finset.univ) (w := ![a / c, b / c, 1 - a / c - b / c])
        (z := ![x, y, 0]) (by
          intro i _
          fin_cases i
          · exact div_nonneg ha hc0.le
          · exact div_nonneg hb hc0.le
          · have : a / c + b / c ≤ 1 := by rw [← add_div, div_le_one hc0]; exact hc
            simp; linarith) (by simp [Fin.sum_univ_three])
        (by intro i _; fin_cases i <;> simp [hx, hy, h0])
      simpa [Fin.sum_univ_three] using h1
    · rw [smul_zero, add_zero, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc0.ne',
        mul_div_cancel₀ _ hc0.ne']

/-- Summation by parts: a function whose first value and whose increments are controlled by a
family belongs to a multiple of the hull of the step functions. -/
theorem mem_hull_of_increments {lo l hi : ℤ} (hl : lo ≤ l) (hh : l ≤ hi) {𝒯 : Set (X →L[ℂ] Y)}
    (N : ℤ → X →L[ℂ] Y) (c : ℤ → ℝ) (hfirst : ∃ d, ∃ T ∈ 𝒯, 0 ≤ d ∧ d ≤ c l ∧ N l = d • T)
    (hincr : ∀ n, l ≤ n → n < hi → ∃ d, ∃ T ∈ 𝒯, 0 ≤ d ∧ d ≤ c (n + 1) - c n ∧
      N (n + 1) - N n = d • T) :
    ∃ y ∈ convexHull ℝ (stepFamily lo hi 𝒯),
      (fun k => if l ≤ k ∧ k ≤ hi then N k else 0) = c hi • y := by
  obtain ⟨d₀, T₀, hT₀, hd₀, hdc, hN₀⟩ := hfirst
  have h0 : (0 : ℤ → X →L[ℂ] Y) ∈ convexHull ℝ (stepFamily lo hi 𝒯) :=
    subset_convexHull ℝ _ (zero_mem_stepFamily (by omega) ⟨T₀, hT₀⟩)
  have hcx := convex_convexHull ℝ (stepFamily lo hi 𝒯)
  have key : ∀ n, l ≤ n → n ≤ hi → 0 ≤ c n ∧ ∃ y ∈ convexHull ℝ (stepFamily lo hi 𝒯),
      (fun k => if l ≤ k ∧ k ≤ hi then N (min k n) else 0) = c n • y := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base =>
      intro _
      refine ⟨hd₀.trans hdc, ?_⟩
      obtain ⟨z, hz, hze⟩ := smul_mem_add hcx h0 hd₀ le_rfl (by simpa using hdc)
        (subset_convexHull ℝ _ (⟨l, T₀, hT₀, hl, by omega, rfl⟩ :
          (fun k => if l ≤ k ∧ k ≤ hi then T₀ else 0) ∈ stepFamily lo hi 𝒯)) h0
      refine ⟨z, hz, ?_⟩
      rw [← hze]
      funext k
      by_cases hk : l ≤ k ∧ k ≤ hi
      · simp [hk, hN₀]
      · simp [hk]
    | succ n hn ih =>
      intro hn1
      obtain ⟨hcn, y, hy, hye⟩ := ih (by omega)
      obtain ⟨d, T, hT, hd, hdc', hNn⟩ := hincr n hn (by omega)
      refine ⟨by linarith, ?_⟩
      obtain ⟨z, hz, hze⟩ := smul_mem_add hcx h0 hcn hd (c := c (n + 1)) (by linarith) hy
        (subset_convexHull ℝ _ (⟨n + 1, T, hT, by omega, by omega, rfl⟩ :
          (fun k => if n + 1 ≤ k ∧ k ≤ hi then T else 0) ∈ stepFamily lo hi 𝒯))
      refine ⟨z, hz, ?_⟩
      rw [← hze, ← hye]
      funext k
      by_cases hk : l ≤ k ∧ k ≤ hi
      · by_cases hk' : n + 1 ≤ k
        · simp only [Pi.add_apply, Pi.smul_apply, ite_eq_left hk, ite_eq_left (And.intro hk' hk.2),
            min_eq_right hk', min_eq_right (show n ≤ k by omega), ← hNn]
          abel
        · simp only [Pi.add_apply, Pi.smul_apply, ite_eq_left hk,
            ite_eq_right (show ¬(n + 1 ≤ k ∧ k ≤ hi) by omega), min_eq_left (show k ≤ n + 1 by omega),
            min_eq_left (show k ≤ n by omega), smul_zero, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, ite_eq_right hk,
          ite_eq_right (show ¬(n + 1 ≤ k ∧ k ≤ hi) by omega), smul_zero, add_zero]
  obtain ⟨-, y, hy, hye⟩ := key hi hh le_rfl
  refine ⟨y, hy, ?_⟩
  rw [← hye]
  funext k
  by_cases hk : l ≤ k ∧ k ≤ hi
  · simp [hk]
  · simp [hk]

/-- The first integer of the dyadic block `(2^{j-1}, 2^j]`. -/
def blockStart (j : ℕ) : ℤ := 2 ^ j / 2 + 1

theorem blockStart_le (j : ℕ) : blockStart j ≤ 2 ^ j := by
  have : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  unfold blockStart; omega

theorem block_scaled {j : ℕ} {k : ℤ} (h1 : blockStart j ≤ k) (h2 : k ≤ 2 ^ j) :
    (k / 2 ^ j : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by
  have h3 : (2 : ℤ) ^ j < 2 * k := by unfold blockStart at h1; omega
  have h4 : (2 : ℝ) ^ j < 2 * k := by exact_mod_cast h3
  have h5 : (k : ℝ) ≤ 2 ^ j := by exact_mod_cast h2
  have h6 : (0 : ℝ) < 2 ^ j := by positivity
  constructor
  · rw [div_le_div_iff₀ (by norm_num) h6]; linarith
  · rw [div_le_one h6]; exact h5

omit [NormedSpace ℂ X] in
/-- Every positive frequency lies in exactly one block. -/
theorem sum_blocks {J : ℕ} {k : ℤ} (hk : 0 < k) (hkJ : k < J) (z : X) :
    ∑ j : Fin J, (if blockStart j ≤ k ∧ k ≤ 2 ^ (j : ℕ) then z else 0) = z := by
  have hex : ∃ j : ℕ, k ≤ 2 ^ j := by
    refine ⟨k.toNat, ?_⟩
    have : k.toNat < 2 ^ k.toNat := Nat.lt_two_pow_self
    have h2 : ((k.toNat : ℕ) : ℤ) < ((2 ^ k.toNat : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2; omega
  classical
  set j₀ := Nat.find hex with hj₀
  have h1 : k ≤ 2 ^ j₀ := Nat.find_spec hex
  have h2 : blockStart j₀ ≤ k := by
    rcases Nat.eq_zero_or_pos j₀ with h | h
    · rw [h, blockStart]; norm_num; omega
    · have hmin := Nat.find_min hex (m := j₀ - 1) (by omega)
      have hpow : (2 : ℤ) ^ j₀ = 2 * 2 ^ (j₀ - 1) := by rw [← pow_succ']; congr 1; omega
      rw [blockStart]; omega
  have hlt : j₀ < J := by
    have h3 : j₀ ≤ k.toNat := Nat.find_min' hex (by
      have : k.toNat < 2 ^ k.toNat := Nat.lt_two_pow_self
      have h2 : ((k.toNat : ℕ) : ℤ) < ((2 ^ k.toNat : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at h2; omega)
    omega
  rw [Finset.sum_eq_single ⟨j₀, hlt⟩]
  · rw [ite_eq_left ⟨h2, h1⟩]
  · intro j _ hj
    rw [ite_eq_right]
    rintro ⟨h3, h4⟩
    have hne : (j : ℕ) ≠ j₀ := fun h => hj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h4 (Nat.find_min hex h)
    · have hpow : (2 : ℤ) * 2 ^ j₀ ≤ 2 ^ (j : ℕ) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h
      rw [blockStart] at h3; omega
  · simp

/-- Multiplication by the weight `1/ψ²` maps the hull of the step functions of a block into
`11.1` times the hull of the step functions of the rotated family. -/
theorem weight_mem_hull (j : ℕ) {𝒯 : Set (X →L[ℂ] Y)} (hne : 𝒯.Nonempty) {y : ℤ → X →L[ℂ] Y}
    (hy : y ∈ convexHull ℝ (stepFamily (blockStart j) (2 ^ j) 𝒯)) :
    ∃ z ∈ convexHull ℝ (stepFamily (blockStart j) (2 ^ j) {R | ∃ t, ∃ T ∈ 𝒯, R = ph t • T}),
      (fun k : ℤ => if blockStart j ≤ k ∧ k ≤ 2 ^ j then weight (k / 2 ^ j) • y k else 0) =
        (11.1 : ℝ) • z := by
  set 𝒯' : Set (X →L[ℂ] Y) := {R | ∃ t, ∃ T ∈ 𝒯, R = ph t • T} with h𝒯'
  set K := convexHull ℝ (stepFamily (blockStart j) (2 ^ j) 𝒯') with hK
  have hKc : Convex ℝ K := convex_convexHull ℝ _
  have hbs := blockStart_le j
  have hne' : 𝒯'.Nonempty := by obtain ⟨T, hT⟩ := hne; exact ⟨_, 0, T, hT, rfl⟩
  have hK0 : (0 : ℤ → X →L[ℂ] Y) ∈ K :=
    subset_convexHull ℝ _ (zero_mem_stepFamily (by omega) hne')
  let L : (ℤ → X →L[ℂ] Y) → ℤ → X →L[ℂ] Y := fun y k =>
    if blockStart j ≤ k ∧ k ≤ 2 ^ j then weight (k / 2 ^ j) • y k else 0
  have hconv : Convex ℝ {y | ∃ z ∈ K, L y = (11.1 : ℝ) • z} := by
    rintro a ⟨z, hz, hza⟩ b ⟨w, hw, hwb⟩ s t hs ht hst
    refine ⟨s • z + t • w, hKc hz hw hs ht hst, ?_⟩
    have : L (s • a + t • b) = s • L a + t • L b := by
      funext k
      by_cases hk : blockStart j ≤ k ∧ k ≤ 2 ^ j
      · simp only [L, ite_eq_left hk, Pi.add_apply, Pi.smul_apply, smul_add]
        rw [smul_comm s, smul_comm t]
      · simp only [L, ite_eq_right hk, Pi.add_apply, Pi.smul_apply, smul_zero, add_zero]
    rw [this, hza, hwb, smul_add, smul_comm s, smul_comm t]
  refine convexHull_min ?_ hconv hy
  rintro _ ⟨l, T, hT, hl1, hl2, rfl⟩
  rcases (show l ≤ 2 ^ j ∨ l = 2 ^ j + 1 by omega) with hl3 | hl3
  swap
  · refine ⟨0, hK0, ?_⟩
    funext k
    by_cases hk : blockStart j ≤ k ∧ k ≤ 2 ^ j
    · simp only [L, ite_eq_left hk, ite_eq_right (show ¬(l ≤ k ∧ k ≤ 2 ^ j) by omega)]; simp
    · simp only [L, ite_eq_right hk]; simp
  obtain ⟨G, hG1, hG2⟩ := exists_weight_majorant
  obtain ⟨t, ht⟩ := exists_ph_eq_neg_one
  have hlI := block_scaled hl1 hl3
  have hcast : (((2 : ℤ) ^ j : ℤ) : ℝ) / 2 ^ j = 1 := by push_cast; exact div_self (by positivity)
  obtain ⟨z, hz, hze⟩ := mem_hull_of_increments (lo := blockStart j) (𝒯 := 𝒯') hl1 hl3
    (fun k : ℤ => weight (k / 2 ^ j) • T)
    (fun n : ℤ => weight (l / 2 ^ j) + (G (n / 2 ^ j) - G (l / 2 ^ j)))
    ⟨weight (l / 2 ^ j), T, ⟨0, T, hT, by rw [ph_zero, one_smul]⟩, (hG2 _ hlI).1, by simp, rfl⟩
    (by
      intro n hn1 hn2
      have hI1 := block_scaled (hl1.trans hn1) hn2.le
      have hI2 := block_scaled (j := j) (k := n + 1) (by omega) (by omega)
      have hle : ((n : ℝ) / 2 ^ j) ≤ (((n + 1 : ℤ) : ℝ) / 2 ^ j) := by
        gcongr; linarith
      have hinc := hG1 _ hI1 _ hI2 hle
      set W1 := weight ((n : ℝ) / 2 ^ j)
      set W2 := weight (((n + 1 : ℤ) : ℝ) / 2 ^ j)
      rcases le_total W1 W2 with h | h
      · refine ⟨W2 - W1, T, ⟨0, T, hT, by rw [ph_zero, one_smul]⟩, by linarith, ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith)] at hinc; linarith
        · rw [← sub_smul]
      · refine ⟨W1 - W2, -T, ⟨t, T, hT, by rw [ht, neg_one_smul]⟩, by linarith, ?_, ?_⟩
        · rw [abs_of_nonpos (by linarith)] at hinc; linarith
        · rw [← sub_smul, smul_neg, ← neg_smul]; congr 1; ring)
  obtain ⟨z', hz', hze'⟩ := smul_mem_add hKc hK0 (a := weight (l / 2 ^ j) +
      (G (((2 : ℤ) ^ j : ℤ) / 2 ^ j) - G (l / 2 ^ j))) (b := 0) (c := 11.1) (by
        have h1 := hG1 _ hlI 1 (by constructor <;> norm_num) hlI.2
        have h2 := (hG2 _ hlI).1
        have h3 := abs_nonneg (weight 1 - weight (l / 2 ^ j))
        rw [hcast]; linarith) le_rfl
      (by rw [hcast, add_zero]; exact (hG2 _ hlI).2) hz hK0
  refine ⟨z', hz', ?_⟩
  rw [← hze', zero_smul, add_zero, ← hze]
  funext k
  by_cases hk : l ≤ k ∧ k ≤ 2 ^ j
  · simp only [L, ite_eq_left hk, ite_eq_left (show blockStart j ≤ k ∧ k ≤ 2 ^ j by omega)]
  · by_cases hk' : blockStart j ≤ k ∧ k ≤ 2 ^ j
    · simp only [L, ite_eq_right hk, ite_eq_left hk', smul_zero]
    · simp only [L, ite_eq_right hk, ite_eq_right hk']

/-! ### The multiplier estimate -/

/-- Multipliers in the hulls of step functions act on mixed norms. -/
theorem mixedNorm_hull_le {p h M : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hXY : SignBound p X h ∨ SignBound p Y h) {𝒯 : Set (X →L[ℂ] Y)} (h𝒯 : RBoundBy p p 𝒯 M)
    (lo hi : Fin J → ℤ) (ν : κ → ℤ) (u : Fin J → κ → X) {N : Fin J → ℤ → X →L[ℂ] Y}
    (hN : ∀ i, N i ∈ convexHull ℝ (stepFamily (lo i) (hi i) 𝒯)) :
    mixedNorm p (fun i => trig ν fun a => N i (ν a) (u i a)) ≤
      h * M * mixedNorm p fun i => trig ν (u i) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine sublinear_le_of_mem_convexHull (Ψ := fun N : Fin J → ℤ → X →L[ℂ] Y =>
    mixedNorm p fun i => trig ν fun a => N i (ν a) (u i a)) ?_ ?_ ?_ hN
  · intro a b
    refine le_trans (le_of_eq ?_) (mixedNorm_add_le hp)
    congr 1; funext i x
    simp [trig, Finset.sum_add_distrib]
  · intro t ht a
    refine le_of_eq ?_
    have : ENNReal.ofReal t = ‖(t : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht]
    rw [this, ← mixedNorm_smul]
    congr 1; funext i x
    simp only [trig, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_comm]; rfl
  · intro N hN
    choose l T hT _ hl hNe using hN
    have rfib : ∀ w : Fin J → κ → X, mixedNorm p (fun i => trig ν fun a => T i (w i a)) ≤
        M * mixedNorm p fun i => trig ν (w i) := by
      intro w
      refine mixedNorm_congr_fibre hp0 hp' (fun i => continuous_trig _ _)
        (fun i => continuous_trig _ _) fun x => ?_
      have : ∀ i, trig ν (fun a => T i (w i a)) x = T i (trig ν (w i) x) := by
        intro i; simp [trig, map_sum]
      simp only [this]
      exact h𝒯.fintype T _ hT
    have e1 : (fun i => trig ν fun a => N i (ν a) (u i a)) = fun i => trig ν fun a =>
        if l i ≤ ν a ∧ ν a ≤ hi i then T i (u i a) else 0 := by
      funext i; congr 1; funext a
      rw [hNe i]
      by_cases hc : l i ≤ ν a ∧ ν a ≤ hi i <;> simp [hc]
    simp only [e1]
    rcases hXY with hX | hY
    · have e2 : (fun i => trig ν fun a =>
          if l i ≤ ν a ∧ ν a ≤ hi i then T i (u i a) else 0) = fun i => trig ν fun a =>
            T i (if l i ≤ ν a ∧ ν a ≤ hi i then u i a else 0) := by
        funext i; congr 1; funext a; split_ifs <;> simp
      rw [e2, mul_comm h M, mul_assoc]
      exact (rfib _).trans (mul_le_mul_right (hX.interval hp hp' ν l hi hl u) M)
    · rw [mul_assoc]
      exact (hY.interval hp hp' ν l hi hl fun i a => T i (u i a)).trans
        (mul_le_mul_right (rfib u) h)

/-- The random signs dualise. -/
theorem eNorm_sum_pairing_le {ι : Type*} [Fintype ι] {p q : ℝ} (hpq : p.HolderConjugate q)
    (g : ι → StrongDual ℂ Y) (y : ι → Y) :
    ‖∑ i, g i (y i)‖ₑ ≤ randNorm (ENNReal.ofReal q) g * randNorm (ENNReal.ofReal p) y := by
  classical
  have hint : ∫ ω : ι → UnitAddCircle, (randSum g (-ω)) (randSum y ω) = ∑ i, g i (y i) := by
    have h1 : ∀ ω : ι → UnitAddCircle, (randSum g (-ω)) (randSum y ω) =
        ∑ i, ∑ j, ph (ω i) * ph (-ω j) * g j (y i) := by
      intro ω
      simp only [randSum, map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, Pi.neg_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hci : ∀ i j, Integrable (fun ω : ι → UnitAddCircle =>
        ph (ω i) * ph (-ω j) * g j (y i)) := by
      intro i j
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      exact HasCompactSupport.of_compactSpace _
    simp only [h1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hci i j]
    simp only [integral_mul_const, integral_ph_mul, ite_mul, one_mul, zero_mul]
    simp
  have hneg : ∫⁻ ω : ι → UnitAddCircle, ‖randSum g (-ω)‖ₑ ^ q = ∫⁻ ω, ‖randSum g ω‖ₑ ^ q :=
    (volume_preserving_pi fun _ : ι =>
      Measure.measurePreserving_neg (volume : Measure UnitAddCircle)).lintegral_comp
        ((continuous_randSum g).eNorm.measurable.pow_const q)
  rw [← hint]
  calc _ ≤ ∫⁻ ω : ι → UnitAddCircle, ‖randSum g (-ω)‖ₑ * ‖randSum y ω‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_mono fun ω => ContinuousLinearMap.le_opENorm _ _)
    _ ≤ (∫⁻ ω : ι → UnitAddCircle, ‖randSum g (-ω)‖ₑ ^ q) ^ (1 / q) *
          (∫⁻ ω : ι → UnitAddCircle, ‖randSum y ω‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq.symm
          ((continuous_randSum g).comp continuous_neg).eNorm.measurable.aemeasurable
          (continuous_randSum y).eNorm.measurable.aemeasurable
    _ = _ := by
        rw [hneg, randNorm, randNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (by simpa using hpq.symm.pos) ENNReal.ofReal_ne_top
          (continuous_randSum g).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hpq.pos) ENNReal.ofReal_ne_top
          (continuous_randSum y).aestronglyMeasurable,
          ENNReal.toReal_ofReal hpq.symm.nonneg, ENNReal.toReal_ofReal hpq.nonneg]

theorem eNorm_sum_integral_le {p q : ℝ} (hpq : p.HolderConjugate q)
    {G : Fin J → UnitAddCircle → StrongDual ℂ Y} {H : Fin J → UnitAddCircle → Y}
    (hG : ∀ i, Continuous (G i)) (hH : ∀ i, Continuous (H i)) :
    ‖∑ i, ∫ x, G i x (H i x)‖ₑ ≤
      mixedNorm (ENNReal.ofReal q) G * mixedNorm (ENNReal.ofReal p) H := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hpq.pos
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hpq.symm.pos
  have hci : ∀ i, Integrable fun x => G i x (H i x) := fun i =>
    ((hG i).clm_apply (hH i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mA := measurable_randNorm_rpow hq0 ENNReal.ofReal_ne_top hG
  have mB := measurable_randNorm_rpow hp0 ENNReal.ofReal_ne_top hH
  rw [ENNReal.toReal_ofReal hpq.symm.nonneg] at mA
  rw [ENNReal.toReal_ofReal hpq.nonneg] at mB
  have mA' : Measurable fun x => randNorm (ENNReal.ofReal q) fun i => G i x := by
    have := mA.pow_const (1 / q)
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hpq.symm.ne_zero, ENNReal.rpow_one] using this
  have mB' : Measurable fun x => randNorm (ENNReal.ofReal p) fun i => H i x := by
    have := mB.pow_const (1 / p)
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hpq.ne_zero, ENNReal.rpow_one] using this
  have root : ∀ {a b : ℝ≥0∞} {r : ℝ}, r ≠ 0 → a ^ r = b → b ^ (1 / r) = a := by
    intro a b r hr h
    rw [← h, ← ENNReal.rpow_mul, mul_one_div_cancel hr, ENNReal.rpow_one]
  have eA := mixedNorm_rpow hq0 ENNReal.ofReal_ne_top hG
  have eB := mixedNorm_rpow hp0 ENNReal.ofReal_ne_top hH
  rw [ENNReal.toReal_ofReal hpq.symm.nonneg] at eA
  rw [ENNReal.toReal_ofReal hpq.nonneg] at eB
  rw [← integral_finsetSum _ fun i _ => hci i]
  calc _ ≤ ∫⁻ x, ‖∑ i, G i x (H i x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, randNorm (ENNReal.ofReal q) (fun i => G i x) *
          randNorm (ENNReal.ofReal p) (fun i => H i x) :=
        lintegral_mono fun x => eNorm_sum_pairing_le hpq _ _
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq.symm mA'.aemeasurable mB'.aemeasurable
    _ = _ := by rw [root hpq.symm.ne_zero eA, root hpq.ne_zero eB]

theorem integral_char (n : ℤ) : ∫ x : UnitAddCircle, ph (n • x) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [ph_zero]
  · rw [ite_eq_right hn]
    refine integral_eq_zero_of_add_right_eq_neg (g := ((1 / (2 * n) : ℝ) : UnitAddCircle))
      fun x => ?_
    have : ph (n • ((1 / (2 * n) : ℝ) : UnitAddCircle)) = -1 := by
      rw [ph_coe, ← Complex.exp_pi_mul_I]
      congr 1
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      push_cast; field_simp
    rw [smul_add, ph_add, this, mul_neg_one]

/-- Orthogonality of the characters. -/
theorem integral_trig_pairing (ν : κ → ℤ) (u : κ → Y) (μ : σ → ℤ) (w : σ → StrongDual ℂ Y) :
    ∫ x, (trig μ w x) (trig ν u x) = ∑ a, ∑ b, if ν a + μ b = 0 then w b (u a) else 0 := by
  have h1 : ∀ x, (trig μ w x) (trig ν u x) =
      ∑ a, ∑ b, ph ((ν a + μ b) • x) * w b (u a) := by
    intro x
    simp only [trig, map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum, add_smul, ph_add]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hci : ∀ a b, Integrable fun x : UnitAddCircle => ph ((ν a + μ b) • x) * w b (u a) :=
    fun a b => ((continuous_char _).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hci i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_char]
  split_ifs <;> simp

/-- The blockwise hypothesis on the positive half-line: on each dyadic block the multiplier is `S`
times a convex average of step functions with values in `𝒯`. -/
def BlockStep (𝒯 : Set (X →L[ℂ] Y)) (S : ℝ) (m : ℤ → X →L[ℂ] Y) : Prop :=
  ∀ j : ℕ, ∃ y ∈ convexHull ℝ (stepFamily (blockStart j) (2 ^ j) 𝒯),
    ∀ k, blockStart j ≤ k → k ≤ 2 ^ j → m k = S • y k

theorem positive_part_le {p q : ℝ} (hpq : p.HolderConjugate q) {h B B' M : ℝ≥0∞}
    (hXY : SignBound (ENNReal.ofReal p) X h ∨ SignBound (ENNReal.ofReal p) Y h)
    (hB : HaarBound (ENNReal.ofReal p) X B)
    (hB' : HaarBound (ENNReal.ofReal q) (StrongDual ℂ Y) B') {𝒯 : Set (X →L[ℂ] Y)}
    (hne : 𝒯.Nonempty) (h𝒯 : RBoundBy (ENNReal.ofReal p) (ENNReal.ofReal p) 𝒯 M) {S : ℝ}
    (hS : 0 ≤ S) {m : ℤ → X →L[ℂ] Y} (hm : BlockStep 𝒯 S m) (ν : κ → ℤ) (v : κ → X) (μ : σ → ℤ)
    (w : σ → StrongDual ℂ Y) :
    ‖∑ a, ∑ b, if ν a + μ b = 0 then w b (if 0 < ν a then m (ν a) (v a) else 0) else 0‖ₑ ≤
      ENNReal.ofReal (11.1 * S) * (h * B * B' * M) *
        (eLpNorm (trig ν v) (ENNReal.ofReal p) volume *
          eLpNorm (trig μ w) (ENNReal.ofReal q) volume) := by
  classical
  have hP1 : 1 ≤ ENNReal.ofReal p := by simpa using hpq.lt.le
  have hQ1 : 1 ≤ ENNReal.ofReal q := by simpa using hpq.symm.lt.le
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ a, ν a < J := by
    refine ⟨(∑ a, (ν a).natAbs) + 1, fun a => ?_⟩
    have h1 : (ν a).natAbs ≤ ∑ a, (ν a).natAbs :=
      Finset.single_le_sum (f := fun a => (ν a).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)
    omega
  choose y hy hmy using hm
  choose z hz hzy using fun j => weight_mem_hull j hne (hy j)
  set ψ : Fin J → ℤ → ℂ := fun j k => ((haarSymbol (k / 2 ^ (j : ℕ)) : ℝ) : ℂ) with hψ
  set N : Fin J → ℤ → X →L[ℂ] Y := fun j => (11.1 * S : ℝ) • z j with hN
  have hNval : ∀ j k, N j k = if blockStart j ≤ k ∧ k ≤ 2 ^ (j : ℕ) then
      weight (k / 2 ^ (j : ℕ)) • m k else 0 := by
    intro j k
    have h1 := congrFun (hzy j) k
    simp only [Pi.smul_apply] at h1
    have : N j k = S • ((11.1 : ℝ) • z j k) := by
      simp only [hN, Pi.smul_apply, smul_smul]; congr 1; ring
    rw [this, ← h1]
    split_ifs with hk
    · rw [hmy j k hk.1 hk.2, smul_comm]
    · simp
  -- the bilinear form is a sum of integrals
  have hsum : (∑ a, ∑ b, if ν a + μ b = 0 then w b (if 0 < ν a then m (ν a) (v a) else 0) else 0) =
      ∑ j : Fin J, ∫ x, (trig μ (fun b => ψ j (μ b) • w b) x)
        (trig ν (fun a => N j (ν a) (ψ j (ν a) • v a)) x) := by
    simp only [integral_trig_pairing]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin J)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin J)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : ν a + μ b = 0
    swap
    · simp [hab]
    simp only [ite_eq_left hab]
    have hμ : μ b = -ν a := by omega
    by_cases hpos : 0 < ν a
    · rw [ite_eq_left hpos, ← sum_blocks hpos (hJ a) (w b (m (ν a) (v a)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hNval]
      by_cases hk : blockStart j ≤ ν a ∧ ν a ≤ 2 ^ (j : ℕ)
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hw := weight_mul (block_scaled hk.1 hk.2)
        have hψ' : ψ j (μ b) = ψ j (ν a) := by
          simp only [hψ, hμ]; push_cast; rw [neg_div, haarSymbol_neg]
        rw [hψ', map_smul, _root_.smul_apply, _root_.smul_apply,
          map_smul, smul_eq_mul, smul_eq_mul]
        have h5 : w b (weight (ν a / 2 ^ (j : ℕ)) • m (ν a) (v a)) =
            (weight (ν a / 2 ^ (j : ℕ)) : ℂ) * w b (m (ν a) (v a)) := by
          rw [← Complex.coe_smul, map_smul, smul_eq_mul]
        rw [h5]
        have hw' : (weight (ν a / 2 ^ (j : ℕ)) : ℂ) * (ψ j (ν a) * ψ j (ν a)) = 1 := by
          simp only [hψ]; exact_mod_cast hw
        linear_combination (-(w b (m (ν a) (v a)))) * hw'
      · rw [ite_eq_right hk, ite_eq_right hk]; simp
    · rw [ite_eq_right hpos, map_zero]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      have h0 : ¬(blockStart j ≤ ν a ∧ ν a ≤ 2 ^ (j : ℕ)) := by
        rintro ⟨h1, -⟩
        have : (0 : ℤ) ≤ 2 ^ (j : ℕ) := by positivity
        rw [blockStart] at h1; omega
      rw [hNval, ite_eq_right h0]; simp
  rw [hsum]
  refine (eNorm_sum_integral_le hpq (fun j => continuous_trig _ _)
    fun j => continuous_trig _ _).trans ?_
  have hG := hB'.mixedNorm_le hQ1 ENNReal.ofReal_ne_top J μ w
  have hF := hB.mixedNorm_le hP1 ENNReal.ofReal_ne_top J ν v
  have hS' : (0 : ℝ) ≤ 11.1 * S := by positivity
  have hH : mixedNorm (ENNReal.ofReal p) (fun j : Fin J =>
      trig ν fun a => N j (ν a) (ψ j (ν a) • v a)) ≤ ENNReal.ofReal (11.1 * S) *
        (h * M * mixedNorm (ENNReal.ofReal p) fun j : Fin J => trig ν fun a => ψ j (ν a) • v a) := by
    have h1 := mixedNorm_hull_le hP1 ENNReal.ofReal_ne_top hXY h𝒯.phase
      (fun j : Fin J => blockStart j) (fun j => 2 ^ (j : ℕ)) ν (fun j a => ψ j (ν a) • v a)
      (N := fun j => z j) fun j => hz j
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    have : ENNReal.ofReal (11.1 * S) = ‖((11.1 * S : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hS']
    rw [this, ← mixedNorm_smul]
    congr 1; funext i x
    simp only [trig, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_comm]
    congr 1
  calc _ ≤ (B' * eLpNorm (trig μ w) (ENNReal.ofReal q) volume) * (ENNReal.ofReal (11.1 * S) *
          (h * M * (B * eLpNorm (trig ν v) (ENNReal.ofReal p) volume))) := by
        refine mul_le_mul' hG (hH.trans ?_)
        gcongr
    _ = _ := by ring

theorem eLpNorm_trig_neg (p : ℝ≥0∞) (ν : κ → ℤ) (v : κ → X) :
    eLpNorm (trig (fun a => -ν a) v) p volume = eLpNorm (trig ν v) p volume := by
  have : trig (fun a => -ν a) v = trig ν v ∘ Neg.neg := by
    funext x; simp [trig]
  rw [this, eLpNorm_comp_measurePreserving (continuous_trig ν v).aestronglyMeasurable
    (Measure.measurePreserving_neg volume)]

theorem eNorm_mean_le {p : ℝ≥0∞} (hp : 1 ≤ p) (ν : κ → ℤ) (v : κ → X) :
    ‖∑ a, if ν a = 0 then v a else 0‖ₑ ≤ eLpNorm (trig ν v) p volume := by
  by_cases hc : CompleteSpace X
  · have h1 : ∫ x, trig ν v x = ∑ a, if ν a = 0 then v a else 0 := by
      have hi : ∀ a, Integrable fun x : UnitAddCircle => ph (ν a • x) • v a := fun a =>
        ((continuous_char (ν a)).smul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      unfold trig
      rw [integral_finsetSum _ fun a _ => hi a]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_smul_const, integral_char]; split_ifs <;> simp
    rw [← h1]
    calc _ ≤ ∫⁻ x, ‖trig ν v x‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (trig ν v) 1 volume := (eLpNorm_one_eq_lintegral_eNorm (continuous_trig ν v).aestronglyMeasurable).symm
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le hp
  · -- pass to a norming functional
    set z := ∑ a, if ν a = 0 then v a else 0 with hz
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℂ z
    have h1 : ∫ x, g (trig ν v x) = g z := by
      have h2 : ∀ x, g (trig ν v x) = ∑ a, ph (ν a • x) * g (v a) := by
        intro x; simp [trig, map_sum]
      have hi : ∀ a, Integrable fun x : UnitAddCircle => ph (ν a • x) * g (v a) := fun a =>
        ((continuous_char (ν a)).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp only [h2]
      rw [integral_finsetSum _ fun a _ => hi a, hz, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_mul_const, integral_char]; split_ifs <;> simp
    have h3 : ‖z‖ₑ = ‖g z‖ₑ := by
      rw [hg2, ← ofReal_norm, ← ofReal_norm]; simp
    rw [h3, ← h1]
    calc _ ≤ ∫⁻ x, ‖g (trig ν v x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ‖trig ν v x‖ₑ := by
          refine lintegral_mono fun x => ?_
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ((g.le_opNorm _).trans ?_)
          exact mul_le_of_le_one_left (norm_nonneg _) hg1
      _ = eLpNorm (trig ν v) 1 volume := (eLpNorm_one_eq_lintegral_eNorm (continuous_trig ν v).aestronglyMeasurable).symm
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le hp

/-- **Operator-valued Marcinkiewicz theorem on the circle**, bilinear form. If on every dyadic block
the multiplier is `S` times an average of step functions with values in a family of random bound
`M`, then its norm is at most `22.2 S h B B' M + ‖m₀‖`. -/
theorem marcinkiewicz_bilinear {p q : ℝ} (hpq : p.HolderConjugate q) {h B B' M : ℝ≥0∞}
    (hXY : SignBound (ENNReal.ofReal p) X h ∨ SignBound (ENNReal.ofReal p) Y h)
    (hB : HaarBound (ENNReal.ofReal p) X B)
    (hB' : HaarBound (ENNReal.ofReal q) (StrongDual ℂ Y) B') {𝒯 : Set (X →L[ℂ] Y)}
    (h𝒯 : RBoundBy (ENNReal.ofReal p) (ENNReal.ofReal p) 𝒯 M) {S : ℝ} (hS : 0 ≤ S)
    {m : ℤ → X →L[ℂ] Y} (hm : BlockStep 𝒯 S m) (hm' : BlockStep 𝒯 S fun k => m (-k))
    (ν : κ → ℤ) (v : κ → X) (μ : σ → ℤ) (w : σ → StrongDual ℂ Y) :
    ‖∫ x, (trig μ w x) (trig ν (fun a => m (ν a) (v a)) x)‖ₑ ≤
      (ENNReal.ofReal (22.2 * S) * (h * B * B' * M) + ‖m 0‖ₑ) *
        (eLpNorm (trig ν v) (ENNReal.ofReal p) volume *
          eLpNorm (trig μ w) (ENNReal.ofReal q) volume) := by
  classical
  have hP1 : 1 ≤ ENNReal.ofReal p := by simpa using hpq.lt.le
  have hQ1 : 1 ≤ ENNReal.ofReal q := by simpa using hpq.symm.lt.le
  have hne : 𝒯.Nonempty := by
    obtain ⟨y, hy, -⟩ := hm 0
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have : stepFamily (blockStart 0) (2 ^ 0) 𝒯 = ∅ := by
      ext N; simp [stepFamily, hcon]
    rw [this, convexHull_empty] at hy
    exact hy
  have h1 := positive_part_le hpq hXY hB hB' hne h𝒯 hS hm ν v μ w
  have h2 := positive_part_le hpq hXY hB hB' hne h𝒯 hS hm' (fun a => -ν a) v (fun b => -μ b) w
  rw [eLpNorm_trig_neg, eLpNorm_trig_neg] at h2
  have h3 : ‖∑ a, ∑ b, if ν a + μ b = 0 then w b (if ν a = 0 then m 0 (v a) else 0) else 0‖ₑ ≤
      ‖m 0‖ₑ * (eLpNorm (trig ν v) (ENNReal.ofReal p) volume *
          eLpNorm (trig μ w) (ENNReal.ofReal q) volume) := by
    have : (∑ a, ∑ b, if ν a + μ b = 0 then w b (if ν a = 0 then m 0 (v a) else 0) else 0) =
        (∑ b, if μ b = 0 then w b else 0) (m 0 (∑ a, if ν a = 0 then v a else 0)) := by
      simp only [map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : ν a = 0 <;> by_cases hb : μ b = 0 <;> simp [ha, hb]
    rw [this]
    calc _ ≤ ‖∑ b, if μ b = 0 then w b else 0‖ₑ * (‖m 0‖ₑ * ‖∑ a, if ν a = 0 then v a else 0‖ₑ) :=
          (ContinuousLinearMap.le_opENorm _ _).trans
            (mul_le_mul_right (ContinuousLinearMap.le_opENorm _ _) _)
      _ ≤ eLpNorm (trig μ w) (ENNReal.ofReal q) volume *
            (‖m 0‖ₑ * eLpNorm (trig ν v) (ENNReal.ofReal p) volume) :=
          mul_le_mul' (eNorm_mean_le hQ1 μ w) (mul_le_mul_right (eNorm_mean_le hP1 ν v) _)
      _ = _ := by ring
  have hsplit : ∫ x, (trig μ w x) (trig ν (fun a => m (ν a) (v a)) x) =
      (∑ a, ∑ b, if ν a + μ b = 0 then w b (if 0 < ν a then m (ν a) (v a) else 0) else 0) +
      (∑ a, ∑ b, if -ν a + -μ b = 0 then
        w b (if 0 < -ν a then m (- -ν a) (v a) else 0) else 0) +
      ∑ a, ∑ b, if ν a + μ b = 0 then w b (if ν a = 0 then m 0 (v a) else 0) else 0 := by
    rw [integral_trig_pairing]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : ν a + μ b = 0
    · rw [ite_eq_left hab, ite_eq_left hab, ite_eq_left (show -ν a + -μ b = 0 by omega), ite_eq_left hab, neg_neg]
      rcases lt_trichotomy (ν a) 0 with h | h | h
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, h]; simp
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · rw [ite_eq_right hab, ite_eq_right hab, ite_eq_right (show ¬(-ν a + -μ b = 0) by omega), ite_eq_right hab]; simp
  rw [hsplit]
  refine ((eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)).trans ?_
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  have : ENNReal.ofReal (22.2 * S) = ENNReal.ofReal (11.1 * S) + ENNReal.ofReal (11.1 * S) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [this]; ring

/-- Mihlin's condition gives the blockwise hypothesis with `S = 1 + log 2`. -/
theorem blockStep_of_mihlin {𝒯 : Set (X →L[ℂ] Y)} {m : ℤ → X →L[ℂ] Y}
    (h1 : ∀ k : ℤ, 0 < k → m k ∈ 𝒯) (h2 : ∀ k : ℤ, 0 < k → (k : ℝ) • (m (k + 1) - m k) ∈ 𝒯) : BlockStep 𝒯 (1 + Real.log 2) m := by
  intro j
  have hbs := blockStart_le j
  have hb0 : 0 < blockStart j := by
    have : (0 : ℤ) < 2 ^ j := by positivity
    unfold blockStart; omega
  have hcx := convex_convexHull ℝ (stepFamily (blockStart j) (2 ^ j) 𝒯)
  have h0 : (0 : ℤ → X →L[ℂ] Y) ∈ convexHull ℝ (stepFamily (blockStart j) (2 ^ j) 𝒯) :=
    subset_convexHull ℝ _ (zero_mem_stepFamily (by omega) ⟨_, h1 1 one_pos⟩)
  obtain ⟨y, hy, hye⟩ := mem_hull_of_increments (𝒯 := 𝒯) le_rfl hbs m
    (fun n => 1 + (Real.log ((n : ℝ) - 1) - Real.log ((blockStart j : ℝ) - 1)))
    ⟨1, m (blockStart j), h1 _ hb0, zero_le_one, by simp, by simp⟩ (by
      intro n hn1 hn2
      have hn2' : 2 ≤ n := by unfold blockStart at hn1 hb0; omega
      have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
      refine ⟨(n : ℝ)⁻¹, _, h2 n (by omega), by positivity, ?_, ?_⟩
      · have h3 := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) - 1) / n by
          apply div_pos <;> linarith)
        rw [Real.log_div (by linarith) (by linarith)] at h3
        have h4 : ((n : ℝ) - 1) / n - 1 = -(n : ℝ)⁻¹ := by field_simp; ring
        push_cast
        rw [show (n : ℝ) + 1 - 1 = n by ring]
        linarith
      · rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul])
  -- the total mass
  have hmass : 0 ≤ 1 + (Real.log ((((2 : ℤ) ^ j : ℤ) : ℝ) - 1) -
        Real.log ((blockStart j : ℝ) - 1)) ∧
      1 + (Real.log ((((2 : ℤ) ^ j : ℤ) : ℝ) - 1) - Real.log ((blockStart j : ℝ) - 1)) ≤
        1 + Real.log 2 := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : blockStart 0 = 1 := by simp [blockStart]
      rw [this]; simp [Real.log_nonneg]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hs : blockStart (i + 1) = 2 ^ i + 1 := by
        rw [blockStart, pow_succ, Int.mul_ediv_cancel _ (by norm_num)]
      have hi : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      have e1 : ((((2 : ℤ) ^ (i + 1) : ℤ) : ℝ) - 1) = 2 * 2 ^ i - 1 := by push_cast; ring
      have e2 : ((blockStart (i + 1) : ℝ) - 1) = 2 ^ i := by rw [hs]; push_cast; ring
      rw [e1, e2]
      have h5 : Real.log (2 ^ i) ≤ Real.log (2 * 2 ^ i - 1) :=
        Real.log_le_log (by linarith) (by linarith)
      have h6 : Real.log (2 * 2 ^ i - 1) ≤ Real.log (2 * 2 ^ i) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity)] at h6
      constructor <;> linarith
  obtain ⟨z, hz, hze⟩ := smul_mem_add (c := 1 + Real.log 2) hcx h0 hmass.1 le_rfl (by rw [add_zero]; exact hmass.2) hy h0
  refine ⟨z, hz, fun k hk1 hk2 => ?_⟩
  have h7 := congrFun hye k
  simp only [ite_eq_left (And.intro hk1 hk2)] at h7
  have h8 := congrFun hze k
  simp only [Pi.add_apply, Pi.smul_apply, smul_zero, add_zero, Pi.zero_apply] at h8 h7
  rw [h7, h8]

/-! ### Necessity -/

/-- **Necessity of random boundedness.** If `T_m` is bounded in `L^p` with constant `C` on
trigonometric polynomials, then `C` is a random bound of the range of `m`. -/
theorem rBoundBy_range_of_multiplier {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {C : ℝ≥0∞}
    {m : ℤ → X →L[ℂ] Y} (hm : ∀ (n : ℕ) (ν : Fin n → ℤ) (v : Fin n → X),
      eLpNorm (trig ν fun a => m (ν a) (v a)) p volume ≤ C * eLpNorm (trig ν v) p volume) :
    RBoundBy p p (range m) C := by
  intro n T x hT
  choose k hk using hT
  have hP : p.toReal ≠ 0 := (ENNReal.toReal_pos hp hp').ne'
  have const : ∀ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℂ W] (y : Fin n → W),
      mixedNorm p (fun i (t : UnitAddCircle) => ph (k i • t) • y i) = randNorm p y := by
    intro W _ _ y
    rw [mixedNorm_modulate hp hp' k (G := fun i _ => y i) fun i => continuous_const]
    refine ENNReal.rpow_left_injective hP ?_
    simp only
    rw [mixedNorm_rpow hp hp' fun i => continuous_const]
    simp
  have const' : mixedNorm p (fun i (t : UnitAddCircle) => ph (k i • t) • x i) = randNorm p x := by
    rw [mixedNorm_modulate hp hp' k (G := fun i _ => x i) fun i => continuous_const]
    refine ENNReal.rpow_left_injective hP ?_
    simp only
    rw [mixedNorm_rpow hp hp' fun i => continuous_const]
    simp
  have hsw : ∀ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℂ W] (y : Fin n → W)
      (ω : Fin n → UnitAddCircle) (t : UnitAddCircle),
      randSum (fun i => ph (k i • t) • y i) ω = trig k (fun i => ph (ω i) • y i) t := by
    intro W _ _ y ω t
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hsw' : ∀ (ω : Fin n → UnitAddCircle) (t : UnitAddCircle),
      randSum (fun i => ph (k i • t) • x i) ω = trig k (fun i => ph (ω i) • x i) t := by
    intro ω t
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [← const, ← const']
  refine eLpNorm_prod_mono hp hp' (continuous_mixed fun i =>
    (continuous_char (k i)).smul continuous_const).stronglyMeasurable (continuous_mixed fun i =>
    (continuous_char (k i)).smul continuous_const).stronglyMeasurable fun ω => ?_
  have a1 : (fun t => randSum (fun i => ph (k i • t) • T i (x i)) ω) =
      trig k fun a => m (k a) (ph (ω a) • x a) := by
    funext t
    rw [hsw]
    congr 1; funext i
    rw [map_smul, hk i]
  have a2 : (fun t => randSum (fun i => ph (k i • t) • x i) ω) =
      trig k fun a => ph (ω a) • x a := by
    funext t; exact hsw' ω t
  change eLpNorm (fun t => randSum (fun i => ph (k i • t) • T i (x i)) ω) p volume ≤
    C * eLpNorm (fun t => randSum (fun i => ph (k i • t) • x i) ω) p volume
  rw [a1, a2]
  exact hm n k fun i => ph (ω i) • x i

end RBoundAndMihlin
