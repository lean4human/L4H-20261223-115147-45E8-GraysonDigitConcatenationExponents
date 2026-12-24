import Target
import CompactFullPrefix
import Extra1545477
import Extra3092224
import Extra3098800
import Extra6188717
import Extra6191693
import Extra6199469
import Extra24753865
import Extra99084345

private theorem verified_grayson_extras : ∀ k ∈ graysonExtra, graysonHit k := by
  intro k hk
  simp only [graysonExtra, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact GraysonFinite.Extra.hit1545477
  · exact GraysonFinite.Extra.hit3092224
  · exact GraysonFinite.Extra.hit3098800
  · exact GraysonFinite.Extra.hit6188717
  · exact GraysonFinite.Extra.hit6191693
  · exact GraysonFinite.Extra.hit6199469
  · exact GraysonFinite.Extra.hit24753865
  · exact GraysonFinite.Extra.hit99084345

theorem wishpool_solution : wishpool_target_prop :=
  ⟨GraysonFinite.Compact.verified_prefix_387589, verified_grayson_extras,
    GraysonFinite.listed_zero_product_clause, GraysonFinite.printed_examples⟩
