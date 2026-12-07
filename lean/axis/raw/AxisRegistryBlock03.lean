import AxisRegistryBase
import AxisRawProof03
import LayerChecks03
import LayerGates03
set_option maxRecDepth 100000
namespace Bohr135.Axis.Raw.Batch03
def entry0 : Entry := ⟨382625021908030133794504704,383229484817837448381857792,476580128926027602693968,0,0,0,controls[0]?.getD #[],stat0⟩
theorem verified0 : entry0.Verified := ⟨row0,stat0_valid,gap0,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry1 : Entry := ⟨383229484817837448381857792,383833947727644762969210880,454026233208827767608237,0,0,0,controls[1]?.getD #[],stat1⟩
theorem verified1 : entry1.Verified := ⟨row1,stat1_valid,gap1,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry2 : Entry := ⟨383833947727644762969210880,384438410637452077556563968,431734757930093458953042,0,0,0,controls[2]?.getD #[],stat2⟩
theorem verified2 : entry2.Verified := ⟨row2,stat2_valid,gap2,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry3 : Entry := ⟨384438410637452077556563968,385042873547259392143917056,409705239820782692113704,0,0,0,controls[3]?.getD #[],stat3⟩
theorem verified3 : entry3.Verified := ⟨row3,stat3_valid,gap3,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry4 : Entry := ⟨385042873547259392143917056,385647336457066706731270144,387936983044275324364501,0,0,0,controls[4]?.getD #[],stat4⟩
theorem verified4 : entry4.Verified := ⟨row4,stat4_valid,gap4,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry5 : Entry := ⟨385647336457066706731270144,386251799366874021318623232,366429477052383834446474,0,0,0,controls[5]?.getD #[],stat5⟩
theorem verified5 : entry5.Verified := ⟨row5,stat5_valid,gap5,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry6 : Entry := ⟨386251799366874021318623232,386856262276681335905976320,345182211685449873637654,0,0,0,controls[6]?.getD #[],stat6⟩
theorem verified6 : entry6.Verified := ⟨row6,stat6_valid,gap6,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry7 : Entry := ⟨386856262276681335905976320,387460725186488650493329408,324194677182483198961468,0,0,0,controls[7]?.getD #[],stat7⟩
theorem verified7 : entry7.Verified := ⟨row7,stat7_valid,gap7,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry8 : Entry := ⟨387460725186488650493329408,388065188096295965080682496,303466364191191747708167,0,0,0,controls[8]?.getD #[],stat8⟩
theorem verified8 : entry8.Verified := ⟨row8,stat8_valid,gap8,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry9 : Entry := ⟨388065188096295965080682496,388669651006103279668035584,282996763777902072886587,0,0,0,controls[9]?.getD #[],stat9⟩
theorem verified9 : entry9.Verified := ⟨row9,stat9_valid,gap9,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry10 : Entry := ⟨388669651006103279668035584,389274113915910594255388672,262785367437369392517149,0,0,0,controls[10]?.getD #[],stat10⟩
theorem verified10 : entry10.Verified := ⟨row10,stat10_valid,gap10,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry11 : Entry := ⟨389274113915910594255388672,389878576825717908842741760,242831667102476539825607,0,0,0,controls[11]?.getD #[],stat11⟩
theorem verified11 : entry11.Verified := ⟨row11,stat11_valid,gap11,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry12 : Entry := ⟨389878576825717908842741760,390483039735525223430094848,223135144344571779060751,0,0,0,controls[12]?.getD #[],stat12⟩
theorem verified12 : entry12.Verified := ⟨row12,stat12_valid,gap12,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry13 : Entry := ⟨390483039735525223430094848,391087502645332538017447936,203695300880616976237239,0,0,0,controls[13]?.getD #[],stat13⟩
theorem verified13 : entry13.Verified := ⟨row13,stat13_valid,gap13,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry14 : Entry := ⟨391087502645332538017447936,391691965555139852604801024,184511631987154600187947,0,0,0,controls[14]?.getD #[],stat14⟩
theorem verified14 : entry14.Verified := ⟨row14,stat14_valid,gap14,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry15 : Entry := ⟨391691965555139852604801024,392296428464947167192154112,165583631414967717666240,0,0,0,controls[15]?.getD #[],stat15⟩
theorem verified15 : entry15.Verified := ⟨row15,stat15_valid,gap15,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry16 : Entry := ⟨392296428464947167192154112,392900891374754481779507200,146910791280776741966777,0,0,0,controls[16]?.getD #[],stat16⟩
theorem verified16 : entry16.Verified := ⟨row16,stat16_valid,gap16,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry17 : Entry := ⟨392900891374754481779507200,393505354284561796366860288,128488587090180457574069,21813839252587703518191131,133966586121181530202942077,1374177176852551667401692,controls[17]?.getD #[],stat17⟩
theorem verified17 : entry17.Verified := ⟨row17,stat17_valid,gap17,fun _ => error17⟩
def entry18 : Entry := ⟨393505354284561796366860288,394109817194369110954213376,110253128230813785633150,21813832134767849334158914,132561102706207199727500656,1377533570893842326358226,controls[18]?.getD #[],stat18⟩
theorem verified18 : entry18.Verified := ⟨row18,stat18_valid,gap18,fun _ => error18⟩
def entry19 : Entry := ⟨394109817194369110954213376,394714280104176425541566464,92226408728207116731350,21813722055436090077615731,131167245338581313483730101,1380905752660484585303592,controls[19]?.getD #[],stat19⟩
theorem verified19 : entry19.Verified := ⟨row19,stat19_valid,gap19,fun _ => error19⟩
def block : List VerifiedEntry := [⟨entry0,verified0⟩,⟨entry1,verified1⟩,⟨entry2,verified2⟩,⟨entry3,verified3⟩,⟨entry4,verified4⟩,⟨entry5,verified5⟩,⟨entry6,verified6⟩,⟨entry7,verified7⟩,⟨entry8,verified8⟩,⟨entry9,verified9⟩,⟨entry10,verified10⟩,⟨entry11,verified11⟩,⟨entry12,verified12⟩,⟨entry13,verified13⟩,⟨entry14,verified14⟩,⟨entry15,verified15⟩,⟨entry16,verified16⟩,⟨entry17,verified17⟩,⟨entry18,verified18⟩,⟨entry19,verified19⟩]
end Bohr135.Axis.Raw.Batch03
