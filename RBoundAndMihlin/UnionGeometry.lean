import RBoundAndMihlin.FamilyAlgebraAndHulls

/-!
# Unions of randomly bounded families

A second randomisation over the blocks, followed by type, Hölder's inequality and cotype. The index
set of the union is arbitrary; a finite sequence of operators meets only finitely many of the sets.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y]

/-- `Y` has type `p` with constant `τ` (at the moment `p`). -/
def TypeBy (p : ℝ≥0∞) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] (τ : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (y : Fin n → Y), randNorm p y ≤ τ * (∑ i, ‖y i‖ₑ ^ p.toReal) ^ (1 / p.toReal)

/-- `X` has cotype `q` with constant `c` (at the moment `q`). -/
def CotypeBy (q : ℝ≥0∞) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (c : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), (∑ i, ‖x i‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤ c * randNorm q x

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The part of a finite sequence which belongs to the block `k`. -/
def block (j : ι → κ) (x : ι → X) (k : κ) (i : ι) : X := if j i = k then x i else 0

/-- A second independent randomisation of the blocks does not change the norm. -/
theorem randNorm_blocks {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (j : ι → κ) (x : ι → X) :
    randNorm p x ^ p.toReal =
      ∫⁻ ω : ι → UnitAddCircle, randNorm p (fun k => randSum (block j x k) ω) ^ p.toReal := by
  have h1 : ∀ (ω' : κ → UnitAddCircle) (ω : ι → UnitAddCircle),
      randSum (fun k => randSum (block j x k) ω) ω' =
        randSum (fun i => ph (ω' (j i)) • x i) ω := by
    intro ω' ω
    simp only [randSum, block, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (j i)]
    · simp [smul_comm (ph (ω' (j i)))]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hc : Continuous fun q : (ι → UnitAddCircle) × (κ → UnitAddCircle) =>
      randSum (fun k => randSum (block j x k) q.1) q.2 := by
    simp only [randSum]; fun_prop
  simp only [randNorm_rpow hp hp']
  rw [lintegral_lintegral_swap (hc.eNorm.measurable.pow_const _).aemeasurable]
  have h2 : ∀ ω' : κ → UnitAddCircle, ∫⁻ ω : ι → UnitAddCircle,
      ‖randSum (fun k => randSum (block j x k) ω) ω'‖ₑ ^ p.toReal =
        ∫⁻ ω : ι → UnitAddCircle, ‖randSum x ω‖ₑ ^ p.toReal := by
    intro ω'
    simp only [h1]
    rw [← randNorm_rpow hp hp', ← randNorm_rpow hp hp']
    exact congrArg (· ^ p.toReal) (randNorm_phase p (fun i => ω' (j i)) x)
  simp only [h2, lintegral_const, measure_univ, mul_one]

theorem TypeBy.blocks {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {τ : ℝ≥0∞} (hY : TypeBy p Y τ) {M : ℕ}
    (j : ι → Fin M) (y : ι → Y) :
    randNorm p y ^ p.toReal ≤
      τ ^ p.toReal * ∑ k, randNorm p (block j y k) ^ p.toReal := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm : ∀ k, Measurable fun ω => ‖randSum (block j y k) ω‖ₑ ^ p.toReal := fun k =>
    (continuous_randSum _).eNorm.measurable.pow_const _
  rw [randNorm_blocks hp hp' j y]
  calc _ ≤ ∫⁻ ω : ι → UnitAddCircle,
        τ ^ p.toReal * ∑ k, ‖randSum (block j y k) ω‖ₑ ^ p.toReal := by
        refine lintegral_mono fun ω => ?_
        refine (ENNReal.rpow_le_rpow (hY M _) hr.le).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
          ENNReal.rpow_one]
    _ = _ := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => hm k),
          lintegral_finsetSum _ fun k _ => hm k]
        simp only [randNorm_rpow hp hp']

theorem CotypeBy.blocks {q : ℝ≥0∞} (hq : q ≠ 0) (hq' : q ≠ ⊤) {c : ℝ≥0∞} (hX : CotypeBy q X c)
    {M : ℕ} (j : ι → Fin M) (x : ι → X) :
    ∑ k, randNorm q (block j x k) ^ q.toReal ≤ c ^ q.toReal * randNorm q x ^ q.toReal := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq hq'
  have hm : ∀ k, Measurable fun ω => ‖randSum (block j x k) ω‖ₑ ^ q.toReal := fun k =>
    (continuous_randSum _).eNorm.measurable.pow_const _
  have hc : Continuous fun z : (ι → UnitAddCircle) × (Fin M → UnitAddCircle) =>
      randSum (fun k => randSum (block j x k) z.1) z.2 := by
    simp only [randSum]; fun_prop
  have hmeas : Measurable fun ω : ι → UnitAddCircle =>
      randNorm q (fun k => randSum (block j x k) ω) ^ q.toReal := by
    simp only [randNorm_rpow hq hq']
    exact (hc.eNorm.measurable.pow_const _).lintegral_prod_right'
  calc _ = ∫⁻ ω : ι → UnitAddCircle, ∑ k, ‖randSum (block j x k) ω‖ₑ ^ q.toReal := by
        rw [lintegral_finsetSum _ fun k _ => hm k]
        simp only [randNorm_rpow hq hq']
    _ ≤ ∫⁻ ω : ι → UnitAddCircle,
        c ^ q.toReal * randNorm q (fun k => randSum (block j x k) ω) ^ q.toReal := by
        refine lintegral_mono fun ω => ?_
        have := ENNReal.rpow_le_rpow (hX M fun k => randSum (block j x k) ω) hr.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
          ENNReal.rpow_one] at this
    _ = _ := by rw [lintegral_const_mul _ hmeas, ← randNorm_blocks hq hq' j x]

/-- The estimate for one block. -/
theorem randNorm_block_le {p : ℝ≥0∞} {M : ℕ} {𝒯 : Fin M → Set (X →L[ℂ] Y)} {ρ : Fin M → ℝ≥0∞}
    (h𝒯 : ∀ k, RBoundBy p p (𝒯 k) (ρ k)) (j : ι → Fin M) (T : ι → X →L[ℂ] Y) (x : ι → X)
    (hT : ∀ i, T i ∈ 𝒯 (j i)) (k : Fin M) :
    randNorm p (block j (fun i => T i (x i)) k) ≤ ρ k * randNorm p (block j x k) := by
  by_cases hk : ∃ i₀, j i₀ = k
  · obtain ⟨i₀, hi₀⟩ := hk
    have h := (h𝒯 k).fintype (fun i => if j i = k then T i else T i₀) (block j x k) fun i => by
      by_cases hi : j i = k
      · simpa [hi] using hi ▸ hT i
      · simpa [hi] using hi₀ ▸ hT i₀
    refine le_trans (le_of_eq ?_) h
    congr 1; funext i
    by_cases hi : j i = k <;> simp [block, hi]
  · push Not at hk
    have : block j (fun i => T i (x i)) k = 0 := by funext i; simp [block, hk i]
    rw [this, randNorm_zero]; exact zero_le

/-- A finite sequence of indices takes its values in a finite set, which can be enumerated without
repetition. -/
theorem exists_fin_blocks {n : ℕ} {K : Type*} (j : Fin n → K) :
    ∃ (M : ℕ) (e : Fin M → K) (l : Fin n → Fin M), Function.Injective e ∧ ∀ i, e (l i) = j i := by
  classical
  let S : Finset K := Finset.univ.image j
  exact ⟨S.card, fun m => (S.equivFin.symm m : K),
    fun i => S.equivFin ⟨j i, Finset.mem_image_of_mem j (Finset.mem_univ i)⟩,
    Subtype.val_injective.comp S.equivFin.symm.injective, fun i => by simp⟩

theorem sum_comp_le_tsum {M : ℕ} {K : Type*} {e : Fin M → K} (he : Function.Injective e)
    (a : K → ℝ≥0∞) : ∑ m, a (e m) ≤ ∑' k, a k := by
  have h : ∑' m, a (e m) = ∑ m, a (e m) := tsum_fintype _
  rw [← h]
  exact tsum_comp_le_tsum_of_injective he a

/-- **Union estimate**, `p < q < ∞`, `1/r = 1/p - 1/q`, for a family of sets of operators with an
arbitrary index type `K`. The sum is taken in `[0, ∞]`. -/
theorem rBoundBy_iUnion {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p < q) (hq : q ≠ ⊤) {r : ℝ}
    (hr : 1 / r = 1 / p.toReal - 1 / q.toReal) {τ c : ℝ≥0∞} (hY : TypeBy p Y τ)
    (hX : CotypeBy q X c) {K : Type*} {𝒯 : K → Set (X →L[ℂ] Y)} {ρ : K → ℝ≥0∞}
    (h𝒯 : ∀ k, RBoundBy p p (𝒯 k) (ρ k)) :
    RBoundBy p q (⋃ k, 𝒯 k) (τ * c * (∑' k, ρ k ^ r) ^ (1 / r)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpt : p ≠ ⊤ := (hpq.trans_le le_top).ne
  have hq0 : q ≠ 0 := (hpq.trans_le' (zero_le)).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hQ : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hPQ : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hpt hq).2 hpq
  have hr0 : 0 < r := by
    have : 0 < 1 / r := by
      rw [hr]; exact sub_pos.2 (one_div_lt_one_div_of_lt hP hPQ)
    exact one_div_pos.1 this
  set P := p.toReal with hPdef
  set Q := q.toReal with hQdef
  intro n T x hT
  choose j₀ hj₀ using fun i => mem_iUnion.1 (hT i)
  obtain ⟨M, e, j, he, hje⟩ := exists_fin_blocks j₀
  have hj : ∀ i, T i ∈ 𝒯 (e (j i)) := fun i => by rw [hje i]; exact hj₀ i
  have hb := randNorm_block_le (𝒯 := fun m => 𝒯 (e m)) (fun m => h𝒯 (e m)) j T x hj
  have hconj : (r / P).HolderConjugate (Q / P) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [one_lt_div hP]
      have h1 : 1 / r < 1 / P := by rw [hr]; linarith [one_div_pos.2 hQ]
      exact (one_div_lt_one_div hr0 hP).1 h1
    · rw [inv_div, inv_div]
      have : P / r = P * (1 / r) := by ring
      rw [this, hr]
      field_simp
      ring
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow
    (sum_comp_le_tsum he fun k => ρ k ^ r) (one_div_nonneg.2 hr0.le)) (τ * c)) (randNorm q x))
  rw [← ENNReal.rpow_le_rpow_iff hP]
  calc randNorm p (fun i => T i (x i)) ^ P
      ≤ τ ^ P * ∑ k, randNorm p (block j (fun i => T i (x i)) k) ^ P := hY.blocks hp0 hpt j _
    _ ≤ τ ^ P * ∑ k, ρ (e k) ^ P * randNorm q (block j x k) ^ P := by
        gcongr with k _
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hP.le]
        refine ENNReal.rpow_le_rpow ((hb k).trans ?_) hP.le
        gcongr
        exact randNorm_mono_exponent hpq.le _
    _ ≤ τ ^ P * ((∑ k, ρ (e k) ^ r) ^ (P / r) *
          (∑ k, randNorm q (block j x k) ^ Q) ^ (P / Q)) := by
        gcongr
        refine (ENNReal.inner_le_Lp_mul_Lq _ _ _ hconj).trans (le_of_eq ?_)
        have e1 : ∀ a : ℝ≥0∞, (a ^ P) ^ (r / P) = a ^ r := fun a => by
          rw [← ENNReal.rpow_mul]; congr 1; field_simp
        have e2 : ∀ a : ℝ≥0∞, (a ^ P) ^ (Q / P) = a ^ Q := fun a => by
          rw [← ENNReal.rpow_mul]; congr 1; field_simp
        simp only [e1, e2, one_div_div]
    _ ≤ τ ^ P * ((∑ k, ρ (e k) ^ r) ^ (P / r) * (c ^ Q * randNorm q x ^ Q) ^ (P / Q)) := by
        gcongr
        exact hX.blocks hq0 hq j x
    _ = (τ * c * (∑ k, ρ (e k) ^ r) ^ (1 / r) * randNorm q x) ^ P := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hQ.le, ← ENNReal.rpow_mul,
          show Q * (P / Q) = P by field_simp, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
          ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
          ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul,
          show 1 / r * P = P / r by ring]
        ring

/-- Union estimate at `q = ∞`, where `r = p`, for an arbitrary index type: only the type of `Y` enters,
and the moment `p` is the same on both sides, since each block of the input is dominated in `L^p` by
the whole input. -/
theorem rBoundBy_iUnion_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {τ : ℝ≥0∞} (hY : TypeBy p Y τ)
    {K : Type*} {𝒯 : K → Set (X →L[ℂ] Y)} {ρ : K → ℝ≥0∞}
    (h𝒯 : ∀ k, RBoundBy p p (𝒯 k) (ρ k)) :
    RBoundBy p p (⋃ k, 𝒯 k) (τ * (∑' k, ρ k ^ p.toReal) ^ (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  intro n T x hT
  choose j₀ hj₀ using fun i => mem_iUnion.1 (hT i)
  obtain ⟨M, e, j, he, hje⟩ := exists_fin_blocks j₀
  have hj : ∀ i, T i ∈ 𝒯 (e (j i)) := fun i => by rw [hje i]; exact hj₀ i
  have hb := randNorm_block_le (𝒯 := fun m => 𝒯 (e m)) (fun m => h𝒯 (e m)) j T x hj
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow
    (sum_comp_le_tsum he fun k => ρ k ^ p.toReal) (one_div_nonneg.2 hP.le)) τ) (randNorm p x))
  rw [← ENNReal.rpow_le_rpow_iff hP]
  calc randNorm p (fun i => T i (x i)) ^ p.toReal
      ≤ τ ^ p.toReal * ∑ k, randNorm p (block j (fun i => T i (x i)) k) ^ p.toReal :=
        hY.blocks hp0 hpt j _
    _ ≤ τ ^ p.toReal * ∑ k, ρ (e k) ^ p.toReal * randNorm p x ^ p.toReal := by
        gcongr with k _
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hP.le]
        refine ENNReal.rpow_le_rpow ((hb k).trans ?_) hP.le
        gcongr
        exact randNorm_select_le hp (fun i => j i = k) x
    _ = _ := by
        rw [← Finset.sum_mul, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
          ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul, one_div_mul_cancel hP.ne',
          ENNReal.rpow_one, mul_assoc]

/-- Union estimate at `p = q`, where `r = ∞` and the sum is a supremum, for an arbitrary index type. -/
theorem rBoundBy_iUnion_sup {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {τ c : ℝ≥0∞} (hY : TypeBy p Y τ)
    (hX : CotypeBy p X c) {K : Type*} {𝒯 : K → Set (X →L[ℂ] Y)} {ρ : K → ℝ≥0∞}
    (h𝒯 : ∀ k, RBoundBy p p (𝒯 k) (ρ k)) : RBoundBy p p (⋃ k, 𝒯 k) (τ * c * ⨆ k, ρ k) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  intro n T x hT
  choose j₀ hj₀ using fun i => mem_iUnion.1 (hT i)
  obtain ⟨M, e, j, he, hje⟩ := exists_fin_blocks j₀
  have hj : ∀ i, T i ∈ 𝒯 (e (j i)) := fun i => by rw [hje i]; exact hj₀ i
  have hb := randNorm_block_le (𝒯 := fun m => 𝒯 (e m)) (fun m => h𝒯 (e m)) j T x hj
  rw [← ENNReal.rpow_le_rpow_iff hP]
  calc randNorm p (fun i => T i (x i)) ^ p.toReal
      ≤ τ ^ p.toReal * ∑ k, randNorm p (block j (fun i => T i (x i)) k) ^ p.toReal :=
        hY.blocks hp0 hpt j _
    _ ≤ τ ^ p.toReal * ∑ k, (⨆ k, ρ k) ^ p.toReal * randNorm p (block j x k) ^ p.toReal := by
        gcongr with k _
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hP.le]
        refine ENNReal.rpow_le_rpow ((hb k).trans ?_) hP.le
        gcongr
        exact le_iSup ρ (e k)
    _ ≤ τ ^ p.toReal * ((⨆ k, ρ k) ^ p.toReal * (c ^ p.toReal * randNorm p x ^ p.toReal)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact hX.blocks hp0 hpt j x
    _ = _ := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hP.le]
        ring

end RBoundAndMihlin
