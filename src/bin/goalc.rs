use std::process::ExitCode;


fn main() -> ExitCode {
    let _table = goalc::OpcodeTable::new();
    ExitCode::SUCCESS
}