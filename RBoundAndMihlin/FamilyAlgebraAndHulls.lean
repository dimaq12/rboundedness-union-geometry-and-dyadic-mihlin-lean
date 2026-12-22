import RBoundAndMihlin.RandomSums

/-!
# Random bounds of families of operators
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

/-- A least constant is attained in a homogeneous inequality. -/
theorem le_sInf_mul {S : Set ℝ≥0∞} {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h0 : b = 0 → a = 0)
    (h : ∀ C ∈ S, a ≤ C * b) : a ≤ sInf S * b := by
  by_cases hb0 : b = 0
  · rw [h0 hb0]; exact zero_le
  · rw [← ENNReal.div_le_iff hb0 hb]
    exact le_sInf fun C hC => (ENNReal.div_le_iff hb0 hb).2 (h C hC)

/-- Sublevel sets of sublinear functionals are convex, so bounds pass to convex hulls in each
coordinate. -/
theorem sublinear_le_of_mem_convexHull {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    {Ψ : (ι → V) → ℝ≥0∞} (hadd : ∀ a b, Ψ (a + b) ≤ Ψ a + Ψ b)
    (hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ a, Ψ (t • a) ≤ ENNReal.ofReal t * Ψ a) {A : ι → Set V}
    {C : ℝ≥0∞} (h : ∀ u, (∀ i, u i ∈ A i) → Ψ u ≤ C) {u : ι → V}
    (hu : ∀ i, u i ∈ convexHull ℝ (A i)) : Ψ u ≤ C := by
  have hc : Convex ℝ {u | Ψ u ≤ C} := by
    intro a ha b hb s t hs ht hst
    calc Ψ (s • a + t • b) ≤ ENNReal.ofReal s * Ψ a + ENNReal.ofReal t * Ψ b :=
          (hadd _ _).trans (add_le_add (hsmul s hs a) (hsmul t ht b))
      _ ≤ ENNReal.ofReal s * C + ENNReal.ofReal t * C := by gcongr <;> assumption
      _ = C := by rw [← add_mul, ← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one, one_mul]
  have hsub : (univ : Set ι).pi A ⊆ {u | Ψ u ≤ C} := fun u hu => h u fun i => hu i (mem_univ i)
  refine convexHull_min hsub hc ?_
  rw [convexHull_pi]
  exact fun i _ => hu i

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- `C` is an `L^p`-`L^q` random bound of the family `𝒯`. -/
def RBoundBy (p q : ℝ≥0∞) (𝒯 : Set (X →L[ℂ] Y)) (C : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (T : Fin n → X →L[ℂ] Y) (x : Fin n → X), (∀ i, T i ∈ 𝒯) →
    randNorm p (fun i => T i (x i)) ≤ C * randNorm q x

/-- The least random bound. -/
noncomputable def rBound (p q : ℝ≥0∞) (𝒯 : Set (X →L[ℂ] Y)) : ℝ≥0∞ := sInf {C | RBoundBy p q 𝒯 C}

theorem rBoundBy_rBound {p q : ℝ≥0∞} (hq : 1 ≤ q) (𝒯 : Set (X →L[ℂ] Y)) :
    RBoundBy p q 𝒯 (rBound p q 𝒯) := by
  intro n T x hT
  refine le_sInf_mul (randNorm_ne_top q x) (fun h => ?_) fun C hC => hC n T x hT
  have hx := randNorm_eq_zero hq h
  have : (fun i => T i (x i)) = 0 := by funext i; simp [hx]
  rw [this, randNorm_zero]

theorem rBound_le {p q : ℝ≥0∞} {𝒯 : Set (X →L[ℂ] Y)} {C : ℝ≥0∞} (h : RBoundBy p q 𝒯 C) :
    rBound p q 𝒯 ≤ C := sInf_le h

/-- The estimate for an arbitrary finite index set. -/
theorem RBoundBy.fintype {p q : ℝ≥0∞} {𝒯 : Set (X →L[ℂ] Y)} {C : ℝ≥0∞} (h : RBoundBy p q 𝒯 C)
    {ι : Type*} [Fintype ι] (T : ι → X →L[ℂ] Y) (x : ι → X) (hT : ∀ i, T i ∈ 𝒯) :
    randNorm p (fun i => T i (x i)) ≤ C * randNorm q x := by
  have e := (Fintype.equivFin ι).symm
  rw [← randNorm_reindex p e fun i => T i (x i), ← randNorm_reindex q e x]
  exact h _ (fun i => T (e i)) (fun i => x (e i)) fun i => hT _

theorem RBoundBy.mono {p q : ℝ≥0∞} {𝒮 𝒯 : Set (X →L[ℂ] Y)} {C : ℝ≥0∞} (h : RBoundBy p q 𝒯 C)
    (hs : 𝒮 ⊆ 𝒯) : RBoundBy p q 𝒮 C := fun n T x hT => h n T x fun i => hs (hT i)

theorem RBoundBy.opNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) {𝒯 : Set (X →L[ℂ] Y)} {C : ℝ≥0∞}
    (h : RBoundBy p p 𝒯 C) {T : X →L[ℂ] Y} (hT : T ∈ 𝒯) (x : X) : ‖T x‖ₑ ≤ C * ‖x‖ₑ := by
  have single : ∀ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℂ W] (w : W),
      randNorm p (fun _ : Fin 1 => w) = ‖w‖ₑ := by
    intro W _ _ w
    have h : ∀ ω : Fin 1 → UnitAddCircle, ‖randSum (fun _ : Fin 1 => w) ω‖ₑ = ‖w‖ₑ := by
      intro ω; simp [randSum, eNorm_ph_smul]
    rw [randNorm, eLpNorm_congr_eNorm_ae (g := fun _ => w) (continuous_randSum _).aestronglyMeasurable
      aestronglyMeasurable_const (Eventually.of_forall h),
      eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
    simp
  have := h 1 (fun _ => T) (fun _ => x) fun _ => hT
  rw [single] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  have h : ∀ ω : Fin 1 → UnitAddCircle, ‖randSum (fun _ : Fin 1 => x) ω‖ₑ = ‖x‖ₑ := by
    intro ω; simp [randSum, eNorm_ph_smul]
  rw [randNorm, eLpNorm_congr_eNorm_ae (g := fun _ => x) (continuous_randSum _).aestronglyMeasurable
    aestronglyMeasurable_const (Eventually.of_forall h),
    eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
  simp

/-- The random bound of a single operator is its norm. -/
theorem rBound_singleton {p : ℝ≥0∞} (hp : 1 ≤ p) (T : X →L[ℂ] Y) :
    rBound p p {T} = ‖T‖ₑ := by
  refine le_antisymm (rBound_le fun n S x hS => ?_) (le_sInf fun C hC => ?_)
  · have h : randSum (fun i => S i (x i)) = fun ω => T (randSum x ω) := by
      funext ω
      simp only [randSum, map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mem_singleton_iff.1 (hS i)]
    rw [randNorm, h, randNorm]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
      (T.continuous.comp (continuous_randSum x)).aestronglyMeasurable
      (Eventually.of_forall fun ω => T.le_opENorm _)
  · by_cases hC' : C = ⊤
    · rw [hC']; exact le_top
    lift C to NNReal using hC'
    have h1 : ‖T‖₊ ≤ C := T.opNNNorm_le_bound C fun x => by
      have := RBoundBy.opNorm_le hp hC (mem_singleton T) x
      simp only [eNorm_eq_nnNorm] at this
      exact_mod_cast this
    rw [eNorm_eq_nnNorm]; exact_mod_cast h1

theorem RBoundBy.add {p q : ℝ≥0∞} (hp : 1 ≤ p) {𝒮 𝒯 : Set (X →L[ℂ] Y)} {C D : ℝ≥0∞}
    (hS : RBoundBy p q 𝒮 C) (hT : RBoundBy p q 𝒯 D) :
    RBoundBy p q {R | ∃ S ∈ 𝒮, ∃ T ∈ 𝒯, R = S + T} (C + D) := by
  intro n R x hR
  choose S hS' T hT' hRe using hR
  have : (fun i => R i (x i)) = (fun i => S i (x i)) + fun i => T i (x i) := by
    funext i; simp [hRe]
  rw [this, add_mul]
  exact (randNorm_add_le hp _ _).trans (add_le_add (hS n S x hS') (hT n T x hT'))

theorem RBoundBy.comp {p q r : ℝ≥0∞} {𝒮 : Set (Y →L[ℂ] Z)} {𝒯 : Set (X →L[ℂ] Y)} {C D : ℝ≥0∞}
    (hS : RBoundBy p q 𝒮 C) (hT : RBoundBy q r 𝒯 D) :
    RBoundBy p r {R | ∃ S ∈ 𝒮, ∃ T ∈ 𝒯, R = S.comp T} (C * D) := by
  intro n R x hR
  choose S hS' T hT' hRe using hR
  have : (fun i => R i (x i)) = fun i => S i (T i (x i)) := by funext i; simp [hRe]
  rw [this, mul_assoc]
  exact (hS n S _ hS').trans (mul_le_mul_right (hT n T x hT') C)

/-- Unimodular multiples do not change a random bound. -/
theorem RBoundBy.phase {p q : ℝ≥0∞} {𝒯 : Set (X →L[ℂ] Y)} {C : ℝ≥0∞} (h : RBoundBy p q 𝒯 C) :
    RBoundBy p q {R | ∃ t, ∃ T ∈ 𝒯, R = ph t • T} C := by
  intro n R x hR
  choose t T hT hRe using hR
  have : (fun i => R i (x i)) = fun i => ph (t i) • T i (x i) := by funext i; simp [hRe]
  rw [this, randNorm_phase]
  exact h n T x hT

theorem randNorm_real_smul_le {ι : Type*} [Fintype ι] (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t)
    (x : ι → X) : randNorm p ((t : ℂ) • x) ≤ ENNReal.ofReal t * randNorm p x := by
  rw [randNorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ht]

/-- A random bound passes to the convex hull. -/
theorem RBoundBy.convexHull {p q : ℝ≥0∞} (hp : 1 ≤ p) {𝒯 : Set (X →L[ℂ] Y)} {C : ℝ≥0∞}
    (h : RBoundBy p q 𝒯 C) : RBoundBy p q (convexHull ℝ 𝒯) C := by
  intro n T x hT
  refine sublinear_le_of_mem_convexHull (Ψ := fun S : Fin n → X →L[ℂ] Y =>
    randNorm p fun i => S i (x i)) (fun a b => ?_) (fun t ht a => ?_) (fun S hS => h n S x hS) hT
  · exact randNorm_add_le hp (fun i => a i (x i)) fun i => b i (x i)
  · refine le_trans (le_of_eq ?_) (randNorm_real_smul_le p ht fun i => a i (x i))
    congr 1

/-- Lower semicontinuity of the norms of random sums. -/
theorem randNorm_le_of_tendsto {ι : Type*} [Fintype ι] {p C : ℝ≥0∞} {y : ℕ → ι → Y} {z : ι → Y}
    (h : ∀ i, Tendsto (fun k => y k i) atTop (𝓝 (z i))) (hC : ∀ k, randNorm p (y k) ≤ C) :
    randNorm p z ≤ C := by
  have h1 : ∀ ω, Tendsto (fun k => randSum (y k) ω) atTop (𝓝 (randSum z ω)) := fun ω =>
    tendsto_finsetSum _ fun i _ => (h i).const_smul (ph (ω i))
  have h2 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p)
    (μ := (volume : Measure (ι → UnitAddCircle))) (f := fun k => randSum (y k))
    (fun k => (continuous_randSum (y k)).aestronglyMeasurable) (randSum z)
    (continuous_randSum z).aestronglyMeasurable (Eventually.of_forall h1)
  exact h2.trans (liminf_le_of_frequently_le' (Frequently.of_forall hC))

/-- A random bound passes to pointwise limits. -/
theorem RBoundBy.of_tendsto {p q : ℝ≥0∞} {𝒯 𝒮 : Set (X →L[ℂ] Y)} {C : ℝ≥0∞}
    (h : RBoundBy p q 𝒯 C)
    (hS : ∀ S ∈ 𝒮, ∃ T : ℕ → X →L[ℂ] Y, (∀ k, T k ∈ 𝒯) ∧
      ∀ x, Tendsto (fun k => T k x) atTop (𝓝 (S x))) : RBoundBy p q 𝒮 C := by
  intro n S x hS'
  have h1 : ∀ i, ∃ T : ℕ → X →L[ℂ] Y, (∀ k, T k ∈ 𝒯) ∧
      ∀ x, Tendsto (fun k => T k x) atTop (𝓝 (S i x)) := fun i => hS (S i) (hS' i)
  choose T hT hlim using h1
  exact randNorm_le_of_tendsto (y := fun k i => T i k (x i)) (fun i => hlim i (x i))
    fun k => h n (fun i => T i k) x fun i => hT i k

end RBoundAndMihlin
