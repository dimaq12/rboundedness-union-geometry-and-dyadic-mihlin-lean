import RBoundAndMihlin.GaussianLaws

/-!
# Gaussian bounds of the unit ball and its rank-one part
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- `C` is a Gaussian bound of the family `𝒯`. -/
def GBoundBy (𝒯 : Set (X →L[ℝ] Y)) (C : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (T : Fin n → X →L[ℝ] Y) (x : Fin n → X), (∀ i, T i ∈ 𝒯) →
    gaussNorm (fun i => T i (x i)) ≤ C * gaussNorm x

/-- The Gaussian bound `γ₂(𝒯)`. -/
noncomputable def gBound (𝒯 : Set (X →L[ℝ] Y)) : ℝ≥0∞ := sInf {C | GBoundBy 𝒯 C}

/-- The Gaussian type 2 constant. -/
noncomputable def gType (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : ℝ≥0∞ :=
  sInf {τ | ∀ (n : ℕ) (y : Fin n → Y), gaussNorm y ≤ τ * sqNorm y}

/-- The Gaussian cotype 2 constant. -/
noncomputable def gCotype (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ≥0∞ :=
  sInf {c | ∀ (n : ℕ) (x : Fin n → X), sqNorm x ≤ c * gaussNorm x}

theorem gauss_le_sInf_mul {S : Set ℝ≥0∞} {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h0 : b = 0 → a = 0)
    (h : ∀ C ∈ S, a ≤ C * b) : a ≤ sInf S * b := by
  by_cases hb0 : b = 0
  · rw [h0 hb0]; exact zero_le
  · rw [← ENNReal.div_le_iff hb0 hb]
    exact le_sInf fun C hC => (ENNReal.div_le_iff hb0 hb).2 (h C hC)

omit [NormedSpace ℝ X] in
theorem sqNorm_zero {ι : Type*} [Fintype ι] : sqNorm (0 : ι → X) = 0 := by simp [sqNorm]

theorem gaussNorm_le_gType {n : ℕ} (y : Fin n → Y) : gaussNorm y ≤ gType Y * sqNorm y :=
  gauss_le_sInf_mul (sqNorm_ne_top y) (fun h => by rw [sqNorm_eq_zero h, gaussNorm_zero])
    fun _ hC => hC n y

theorem sqNorm_le_gCotype {n : ℕ} (x : Fin n → X) : sqNorm x ≤ gCotype X * gaussNorm x :=
  gauss_le_sInf_mul (gaussNorm_ne_top x) (fun h => by rw [gaussNorm_eq_zero h, sqNorm_zero])
    fun _ hC => hC n x

theorem gBoundBy_gBound (𝒯 : Set (X →L[ℝ] Y)) : GBoundBy 𝒯 (gBound 𝒯) := by
  intro n T x hT
  refine gauss_le_sInf_mul (gaussNorm_ne_top x) (fun h => ?_) fun C hC => hC n T x hT
  have : (fun i => T i (x i)) = 0 := by funext i; simp [gaussNorm_eq_zero h]
  rw [this, gaussNorm_zero]

theorem GBoundBy.fintype {𝒯 : Set (X →L[ℝ] Y)} {C : ℝ≥0∞} (h : GBoundBy 𝒯 C) {ι : Type*}
    [Fintype ι] (T : ι → X →L[ℝ] Y) (x : ι → X) (hT : ∀ i, T i ∈ 𝒯) :
    gaussNorm (fun i => T i (x i)) ≤ C * gaussNorm x := by
  have e := (Fintype.equivFin ι).symm
  rw [← gaussNorm_reindex e fun i => T i (x i), ← gaussNorm_reindex e x]
  exact h _ (fun i => T (e i)) (fun i => x (e i)) fun i => hT _

/-- The unit ball of `L(X, Y)`. -/
def unitBall (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] : Set (X →L[ℝ] Y) := {T | ‖T‖ ≤ 1}

/-- The contractions `x ↦ φ(x) y`. -/
def rankOneBall (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] : Set (X →L[ℝ] Y) :=
  {T | ‖T‖ ≤ 1 ∧ ∃ (φ : StrongDual ℝ X) (y : Y), T = φ.smulRight y}

/-- The tensor argument. -/
theorem sqNorm_mul_gaussNorm_le {C : ℝ≥0∞} (h : GBoundBy (rankOneBall X Y) C) {n m : ℕ}
    (x : Fin n → X) (y : Fin m → Y) :
    sqNorm x * gaussNorm y ≤ C * (sqNorm y * gaussNorm x) := by
  choose φ hφ1 hφ2 using fun i => exists_dual_vector'' ℝ (x i)
  have hT : ∀ q : Fin n × Fin m, (φ q.1).smulRight (‖y q.2‖⁻¹ • y q.2) ∈ rankOneBall X Y := by
    intro q
    refine ⟨?_, _, _, rfl⟩
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_inv, norm_norm]
    exact (mul_le_of_le_one_left (by positivity) (hφ1 _)).trans inv_mul_le_one
  have h1 := h.fintype (fun q : Fin n × Fin m => (φ q.1).smulRight (‖y q.2‖⁻¹ • y q.2))
    (fun q => ‖y q.2‖ • x q.1) hT
  have e1 : (fun q : Fin n × Fin m =>
      ((φ q.1).smulRight (‖y q.2‖⁻¹ • y q.2)) (‖y q.2‖ • x q.1)) = fun q => ‖x q.1‖ • y q.2 := by
    funext q
    rw [ContinuousLinearMap.smulRight_apply, map_smul, hφ2, smul_smul]
    by_cases hy : y q.2 = 0
    · simp [hy]
    · have : ‖y q.2‖ ≠ 0 := norm_ne_zero_iff.2 hy
      congr 1
      simp only [smul_eq_mul, RCLike.ofReal_real_eq_id, id]
      field_simp
  have e2 : gaussNorm (fun q : Fin n × Fin m => ‖y q.2‖ • x q.1) = sqNorm y * gaussNorm x := by
    have := gaussNorm_array (fun k => ‖y k‖) x
    rw [← gaussNorm_reindex (Equiv.prodComm (Fin n) (Fin m))] at this
    simpa [sqNorm] using this
  have e3 := gaussNorm_array (fun i => ‖x i‖) y
  have e4 : sqNorm (fun i => ‖x i‖) = sqNorm x := by simp [sqNorm]
  rw [e1, e3, e4, e2] at h1
  exact h1

/-- **Rank-one factorisation.** The Gaussian bound of the unit ball of `L(X, Y)`, and already that
of its rank-one part, is the product of the type 2 constant of `Y` and the cotype 2 constant
of `X`. -/
theorem gBound_unitBall : gBound (rankOneBall X Y) = gType Y * gCotype X ∧
    gBound (unitBall X Y) = gType Y * gCotype X := by
  have hsub : rankOneBall X Y ⊆ unitBall X Y := fun T hT => hT.1
  have h1 : gBound (rankOneBall X Y) ≤ gBound (unitBall X Y) :=
    sInf_le_sInf fun C hC n T x hT => hC n T x fun i => hsub (hT i)
  have h2 : gBound (unitBall X Y) ≤ gType Y * gCotype X := by
    refine sInf_le fun n T x hT => ?_
    calc _ ≤ gType Y * sqNorm fun i => T i (x i) := gaussNorm_le_gType _
      _ ≤ gType Y * sqNorm x := by
          refine mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ?_)
            (by norm_num)) _
          gcongr
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal (((T i).le_opNorm _).trans ?_)
          exact mul_le_of_le_one_left (norm_nonneg _) (hT i)
      _ ≤ gType Y * (gCotype X * gaussNorm x) := mul_le_mul_right (sqNorm_le_gCotype x) _
      _ = _ := (mul_assoc _ _ _).symm
  have h3 : gType Y * gCotype X ≤ gBound (rankOneBall X Y) := by
    set G := gBound (rankOneBall X Y) with hG
    by_cases hGt : G = ⊤
    · rw [hGt]; exact le_top
    have key : ∀ (n : ℕ) (x : Fin n → X), gType Y * sqNorm x ≤ G * gaussNorm x := by
      intro n x
      by_cases hx : sqNorm x = 0
      · rw [hx, mul_zero]; exact zero_le
      rw [← ENNReal.le_div_iff_mul_le (Or.inl hx) (Or.inl (sqNorm_ne_top x))]
      refine sInf_le fun m y => ?_
      rw [ENNReal.div_mul _ (Or.inl hx) (Or.inl (sqNorm_ne_top x))]
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by
        exact ENNReal.div_ne_zero.2 ⟨hx, sqNorm_ne_top y⟩)) (Or.inr (ENNReal.mul_ne_top hGt
          (gaussNorm_ne_top x)))]
      by_cases hy : sqNorm y = 0
      · rw [sqNorm_eq_zero hy, gaussNorm_zero, zero_mul]; exact zero_le
      rw [mul_div_assoc', ENNReal.div_le_iff hy (sqNorm_ne_top y), mul_comm (gaussNorm y)]
      refine (sqNorm_mul_gaussNorm_le (gBoundBy_gBound _) x y).trans (le_of_eq ?_)
      rw [← hG]; ring
    by_cases ht0 : gType Y = 0
    · rw [ht0, zero_mul]; exact zero_le
    by_cases htt : gType Y = ⊤
    · have hz : gCotype X = 0 := by
        refine le_antisymm (sInf_le fun n x => ?_) (zero_le)
        by_contra hcon
        have hx : sqNorm x ≠ 0 := by
          intro h; rw [h] at hcon; exact hcon (zero_le)
        have := key n x
        rw [htt, ENNReal.top_mul hx, top_le_iff] at this
        exact ENNReal.mul_ne_top hGt (gaussNorm_ne_top x) this
      rw [hz, mul_zero]; exact zero_le
    · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htt)]
      refine sInf_le fun n x => ?_
      rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl htt),
        mul_comm]
      exact key n x
  exact ⟨le_antisymm (h1.trans h2) h3, le_antisymm h2 (h3.trans h1)⟩

/-- Uniform boundedness implies Gaussian boundedness exactly when `Y` has type 2 and `X` has
cotype 2 (for nonzero spaces). -/
theorem gBound_unitBall_lt_top_iff [Nontrivial X] [Nontrivial Y] :
    gBound (unitBall X Y) < ⊤ ↔ gType Y < ⊤ ∧ gCotype X < ⊤ := by
  have ht : gType Y ≠ 0 := by
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    intro h
    have := gaussNorm_le_gType fun _ : Fin 1 => y
    rw [h, zero_mul] at this
    exact hy (congrFun (gaussNorm_eq_zero (le_antisymm this (zero_le))) 0)
  have hc : gCotype X ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    intro h
    have := sqNorm_le_gCotype fun _ : Fin 1 => x
    rw [h, zero_mul] at this
    exact hx (congrFun (sqNorm_eq_zero (le_antisymm this (zero_le))) 0)
  rw [gBound_unitBall.2, ENNReal.mul_lt_top_iff]
  constructor
  · rintro (h | h | h)
    · exact h
    · exact absurd h ht
    · exact absurd h hc
  · exact Or.inl

end RBoundAndMihlin
