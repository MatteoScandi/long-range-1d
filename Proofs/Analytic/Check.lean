import Analytic.Main
import Analytic.Holder
import Analytic.OneSpacer
import Analytic.Params
import Analytic.StarComp

/-! Axiom audit: every result depends only on `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms Analytic.Main.analyticity
#print axioms Analytic.Fekete.free_energy_real
#print axioms Analytic.Fekete.limit_along_blocks
#print axioms Analytic.StarComp.prod_add_expand
#print axioms Analytic.StarComp.dyson_term_expand
#print axioms Analytic.StarComp.expand_320
#print axioms Analytic.Holder.holder_list
#print axioms Analytic.Holder.holder_gibbs
#print axioms Analytic.Holder.holder_strip
#print axioms Analytic.KP.Xi_ne_zero
#print axioms Analytic.KP.norm_Xi_ge
#print axioms Analytic.KP.exists_log
#print axioms Analytic.Tree.Phi_le
#print axioms Analytic.Polymer.KP_criterion
#print axioms Analytic.Polymer.log_bound
#print axioms Analytic.OneSpacer.three_lines_gauss
#print axioms Analytic.OneSpacer.imag_line_bound
#print axioms Analytic.OneSpacer.term_bound
#print axioms Analytic.OneSpacer.master_bound
#print axioms Analytic.OneSpacer.oneSpacer_limit
#print axioms Analytic.Params.choose
#print axioms Analytic.Params.sum_exp_sub_one_le
