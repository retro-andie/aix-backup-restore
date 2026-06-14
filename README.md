A portable version of the AIX backup and restore commands.
These only support the backup/restore byname functions. The byinode options 
was basically a port of the BSD dump command.

This is mostly intended so that backup file formatted files (bff) can be 
restored on non-AIX machines. BFF was used for LPP/installps and mksysb files.
